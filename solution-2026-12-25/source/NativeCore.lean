import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Native O35 finite adaptive tree and probability interval kernel.
This module has no unproved declarations. It formalizes actual persistent-table
experiments, not the entire compact-locus result. -/
namespace O35Formal
noncomputable section

inductive Graph
  | xy | yx
  deriving DecidableEq

structure Model where
  graph : Graph
  theta : Fin 3 → ℝ

def admissible (lam : ℝ) (m : Model) : Prop :=
  (∀ i, lam ≤ m.theta i ∧ m.theta i ≤ 1 - lam) ∧
  lam ≤ |m.theta 1 - m.theta 2|

def Op (p : ℝ) (j : Fin 4) : ℝ :=
  if j = 0 then p else if j = 1 then 1-p else if j = 2 then 0 else 1

def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def bitIndex (b : Bool) : Fin 2 := if b then 1 else 0

def childParam (m : Model) (root : Bool) : ℝ :=
  if root then m.theta 2 else m.theta 1

def score (g : Fin 2 → Fin 2 → ℝ) (m : Model) (i j : Fin 4) : ℝ :=
  let r := if m.graph = Graph.xy then i else j
  let c := if m.graph = Graph.xy then j else i
  ∑ a : Bool, ∑ b : Bool,
    bitMass (Op (m.theta 0) r) a *
    bitMass (Op (childParam m a) c) b *
    (if m.graph = Graph.xy then g (bitIndex a) (bitIndex b)
      else g (bitIndex b) (bitIndex a))

structure Query where
  w : Fin 4 → Fin 4 → ℚ
  nonneg : ∀ i j, 0 ≤ w i j
  sum_one : ∑ i, ∑ j, w i j = 1

def queryScore (g : Fin 2 → Fin 2 → ℝ) (m : Model) (q : Query) : ℝ :=
  ∑ i, ∑ j, (q.w i j : ℝ) * score g m i j

structure Report where
  graph : Graph
  theta : Fin 3 → ℝ
  valid : ∀ i, 0 ≤ theta i ∧ theta i ≤ 1

def physicalLoss (m : Model) (y : Report) : ℝ :=
  if m.graph = y.graph then
    max |m.theta 0-y.theta 0| (max |m.theta 1-y.theta 1| |m.theta 2-y.theta 2|)
  else 1

theorem physicalLoss_nonneg (m : Model) (y : Report) : 0 ≤ physicalLoss m y := by
  unfold physicalLoss
  split
  · exact le_trans (abs_nonneg _) (le_max_left _ _)
  · norm_num

theorem physicalLoss_le_one (m : Model) (y : Report)
    (hm : ∀ i, 0 ≤ m.theta i ∧ m.theta i ≤ 1) : physicalLoss m y ≤ 1 := by
  unfold physicalLoss
  split
  · apply max_le
    · rw [abs_le]
      have h := hm 0
      have hy := y.valid 0
      constructor <;> linarith
    · apply max_le
      · rw [abs_le]
        have h := hm 1
        have hy := y.valid 1
        constructor <;> linarith
      · rw [abs_le]
        have h := hm 2
        have hy := y.valid 2
        constructor <;> linarith
  · norm_num

def regret (s p : ℝ) : ℝ := max s 0 * (1-p) + max (-s) 0 * p

def lo (δ s : ℝ) : ℝ := if δ < s then 1 - δ/s else 0
def hi (δ s : ℝ) : ℝ := 1 - lo δ (-s)

theorem lo_bounds (δ s : ℝ) (hδ : 0 ≤ δ) : 0 ≤ lo δ s ∧ lo δ s ≤ 1 := by
  unfold lo
  split
  · rename_i h
    have hp : 0 < s := lt_of_le_of_lt hδ h
    have hdiv : 0 ≤ δ / s := div_nonneg hδ hp.le
    have hd1 : δ / s ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
    constructor <;> linarith
  · norm_num

theorem lo_le_hi (δ s : ℝ) (hδ : 0 ≤ δ) : lo δ s ≤ hi δ s := by
  unfold hi
  by_cases h : δ < s
  · have hn : ¬ δ < -s := by linarith
    have hz : lo δ (-s) = 0 := by simp [lo,hn]
    rw [hz,sub_zero]
    exact (lo_bounds δ s hδ).2
  · have hb := (lo_bounds δ (-s) hδ).2
    have hz : lo δ s = 0 := by simp [lo,h]
    rw [hz]
    linarith

theorem legal_iff_interval (δ s p : ℝ) (hδ : 0 ≤ δ) (hp : 0 ≤ p ∧ p ≤ 1) :
    regret s p ≤ δ ↔ lo δ s ≤ p ∧ p ≤ hi δ s := by
  by_cases hs : 0 ≤ s
  · have hn : ¬δ < -s := by linarith
    have hu : hi δ s = 1 := by simp [hi,lo,hn]
    have hr : regret s p = s*(1-p) := by
      simp [regret,max_eq_left hs,max_eq_right (by linarith : -s ≤ 0)]
    rw [hr,hu]
    by_cases hh : δ < s
    · have hsp : 0 < s := lt_of_le_of_lt hδ hh
      simp only [lo,if_pos hh]
      constructor
      · intro h
        constructor
        · have h1 : 1-p ≤ δ/s := (le_div_iff₀ hsp).2 (by nlinarith)
          linarith
        · exact hp.2
      · intro h
        have h1 : 1-p ≤ δ/s := by linarith [h.1]
        have h2 := (le_div_iff₀ hsp).1 h1
        nlinarith
    · simp only [lo,if_neg hh]
      constructor
      · intro _; exact hp
      · intro _
        have hm : 0 ≤ s*p := mul_nonneg hs hp.1
        linarith
  · have hsn : 0 ≤ -s := by linarith
    have hn : ¬δ < s := by linarith
    have hl : lo δ s = 0 := by simp [lo,hn]
    have hr : regret s p = (-s)*p := by
      simp [regret,max_eq_right (by linarith : s ≤ 0),max_eq_left hsn]
    rw [hr,hl]
    unfold hi
    by_cases hh : δ < -s
    · have hsp : 0 < -s := lt_of_le_of_lt hδ hh
      simp only [lo,if_pos hh]
      constructor
      · intro h
        constructor
        · exact hp.1
        · have h1 : p ≤ δ/(-s) := (le_div_iff₀ hsp).2 (by nlinarith)
          linarith
      · intro h
        have h1 : p ≤ δ/(-s) := by linarith [h.2]
        have h2 := (le_div_iff₀ hsp).1 h1
        nlinarith
    · simp only [lo,if_neg hh,sub_zero]
      constructor
      · intro _; exact hp
      · intro _
        have hm : 0 ≤ (-s)*(1-p) := mul_nonneg hsn (by linarith)
        linarith

def corrupt (z p : ℝ) : ℝ := z+(1-2*z)*p

theorem corrupt_interval (z l u p : ℝ) (hz : z < 1/2) :
    (l ≤ p ∧ p ≤ u) ↔
    (corrupt z l ≤ corrupt z p ∧ corrupt z p ≤ corrupt z u) := by
  have h : 0 < 1-2*z := by linarith
  unfold corrupt
  constructor
  · intro hp
    constructor
    · linarith [mul_le_mul_of_nonneg_left hp.1 h.le]
    · linarith [mul_le_mul_of_nonneg_left hp.2 h.le]
  · intro hp
    constructor
    · by_contra! hn
      have hm := mul_pos h (sub_pos.mpr hn)
      nlinarith [hp.1]
    · by_contra! hn
      have hm := mul_pos h (sub_pos.mpr hn)
      nlinarith [hp.2]

inductive Tree (Q Y : Type) where
  | leaf : Y → Tree Q Y
  | read : Q → Tree Q Y → Tree Q Y → Tree Q Y

def depth {Q Y : Type} : Tree Q Y → ℕ
  | .leaf _ => 0
  | .read _ a b => 1 + max (depth a) (depth b)

def risk {Q Y : Type} (p : Q → ℝ) (loss : Y → ℝ) : Tree Q Y → ℝ
  | .leaf y => loss y
  | .read q a b => (1-p q)*risk p loss a + p q*risk p loss b

theorem risk_bounds {Q Y : Type} (p : Q → ℝ) (loss : Y → ℝ)
    (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1)
    (hl : ∀ y, 0 ≤ loss y ∧ loss y ≤ 1)
    (t : Tree Q Y) : 0 ≤ risk p loss t ∧ risk p loss t ≤ 1 := by
  induction t with
  | leaf y => exact hl y
  | read q a b ha hb =>
    simp only [risk]
    have hq := hp q
    have h0 : 0 ≤ 1-p q := by linarith
    constructor
    · exact add_nonneg (mul_nonneg h0 ha.1) (mul_nonneg hq.1 hb.1)
    · have ha' := mul_le_mul_of_nonneg_left ha.2 h0
      have hb' := mul_le_mul_of_nonneg_left hb.2 hq.1
      linarith

theorem risk_transfer_upper {Q Y : Type} (p p' : Q → ℝ) (l l' : Y → ℝ)
    (ρ η : ℝ) (hρ : 0 ≤ ρ)
    (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1)
    (hp' : ∀ q, 0 ≤ p' q ∧ p' q ≤ 1)
    (hl' : ∀ y, 0 ≤ l' y ∧ l' y ≤ 1)
    (hprob : ∀ q, |p q-p' q| ≤ ρ)
    (hloss : ∀ y, l y ≤ l' y+η)
    (t : Tree Q Y) :
    risk p l t ≤ risk p' l' t + η + (depth t : ℝ)*ρ := by
  induction t with
  | leaf y => simpa [risk,depth] using hloss y
  | read q a b ha hb =>
    simp only [risk, depth, Nat.cast_add, Nat.cast_one, Nat.cast_max]
    have hq := hp q
    have h0 : 0 ≤ 1-p q := by linarith
    have ha' := mul_le_mul_of_nonneg_left ha h0
    have hb' := mul_le_mul_of_nonneg_left hb hq.1
    have hA := risk_bounds p' l' hp' hl' a
    have hB := risk_bounds p' l' hp' hl' b
    have hD : |risk p' l' b-risk p' l' a| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hprod : (p q-p' q)*(risk p' l' b-risk p' l' a) ≤ ρ := by
      calc
        _ ≤ |(p q-p' q)*(risk p' l' b-risk p' l' a)| := le_abs_self _
        _ = |p q-p' q| * |risk p' l' b-risk p' l' a| := abs_mul _ _
        _ ≤ ρ*1 := mul_le_mul (hprob q) hD (abs_nonneg _) hρ
        _ = ρ := mul_one _
    have hmaxa : (depth a : ℝ)*ρ ≤ max (depth a : ℝ) (depth b : ℝ)*ρ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hρ
    have hmaxb : (depth b : ℝ)*ρ ≤ max (depth a : ℝ) (depth b : ℝ)*ρ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hρ
    have hma := mul_le_mul_of_nonneg_left hmaxa h0
    have hmb := mul_le_mul_of_nonneg_left hmaxb hq.1
    nlinarith [ha',hb',hprod,hma,hmb]

#print axioms physicalLoss_nonneg
#print axioms physicalLoss_le_one
#print axioms lo_bounds
#print axioms lo_le_hi
#print axioms legal_iff_interval
#print axioms corrupt_interval
#print axioms risk_bounds
#print axioms risk_transfer_upper

theorem lo_diff_ordered (δ s t : ℝ) (hδ : 0 < δ) (hst : s ≤ t) :
    0 ≤ lo δ t - lo δ s ∧ lo δ t - lo δ s ≤ (t-s)/δ := by
  by_cases ht : δ < t
  · have htp : 0 < t := lt_trans hδ ht
    by_cases hs : δ < s
    · have hsp : 0 < s := lt_trans hδ hs
      simp only [lo,if_pos ht,if_pos hs]
      have hEq : (1-δ/t)-(1-δ/s) = (t-s)*(δ/(s*t)) := by
        field_simp
        ring
      rw [hEq]
      constructor
      · exact mul_nonneg (sub_nonneg.mpr hst) (div_nonneg hδ.le (mul_nonneg hsp.le htp.le))
      · have hb : δ / (s*t) ≤ 1/δ := by
          apply (div_le_div_iff₀ (mul_pos hsp htp) hδ).2
          simpa only [one_mul] using mul_le_mul hs.le ht.le hδ.le hsp.le
        calc
          _ ≤ (t-s)*(1/δ) := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hst)
          _ = (t-s)/δ := by ring
    · simp only [lo,if_pos ht,if_neg hs,sub_zero]
      have hEq : 1-δ/t = (t-δ)/t := by field_simp
      rw [hEq]
      constructor
      · exact div_nonneg (sub_nonneg.mpr ht.le) htp.le
      · apply (div_le_div_iff₀ htp hδ).2
        have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_left (le_of_not_gt hs) t) hδ.le
        -- direct two-step comparison of numerator and denominator
        calc
          (t-δ)*δ ≤ (t-δ)*t := mul_le_mul_of_nonneg_left ht.le (sub_nonneg.mpr ht.le)
          _ ≤ (t-s)*t := mul_le_mul_of_nonneg_right (by linarith [le_of_not_gt hs]) htp.le
  · have hs : ¬δ < s := by linarith [le_of_not_gt ht]
    simp only [lo,if_neg ht,if_neg hs,sub_self,le_refl,true_and]
    exact div_nonneg (sub_nonneg.mpr hst) hδ.le

theorem lo_lipschitz (δ s t : ℝ) (hδ : 0 < δ) :
    |lo δ s-lo δ t| ≤ |s-t|/δ := by
  rcases le_total s t with h|h
  · have hh := lo_diff_ordered δ s t hδ h
    rw [abs_of_nonpos (by linarith [hh.1] : lo δ s-lo δ t ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using hh.2
  · have hh := lo_diff_ordered δ t s hδ h
    rw [abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh.2

theorem hi_lipschitz (δ s t : ℝ) (hδ : 0 < δ) :
    |hi δ s-hi δ t| ≤ |s-t|/δ := by
  have h := lo_lipschitz δ (-t) (-s) hδ
  have h1 : hi δ s - hi δ t = lo δ (-t)-lo δ (-s) := by unfold hi; ring
  have h2 : -t - (-s) = s-t := by ring
  rw [h1]
  simpa only [h2] using h

def project (l u p : ℝ) : ℝ := max l (min u p)

theorem project_in_interval (l u p : ℝ) (h : l ≤ u) :
    l ≤ project l u p ∧ project l u p ≤ u := by
  exact ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem projection_transfer (l u l' u' p e : ℝ)
    (hp : l ≤ p ∧ p ≤ u) (h' : l' ≤ u')
    (hl : |l'-l| ≤ e) (hu : |u'-u| ≤ e) :
    |project l' u' p-p| ≤ e := by
  rw [abs_le] at hl hu ⊢
  unfold project
  rcases le_total l' p with hlow|hlow
  · rcases le_total p u' with hup|hup
    · rw [min_eq_right hup,max_eq_right hlow]
      constructor <;> linarith [hl.1,hl.2]
    · have h1 : min u' p = u' := min_eq_left hup
      rw [h1,max_eq_right h']
      constructor <;> linarith [hu.1,hu.2,hp.2]
  · have hup : p ≤ u' := le_trans hlow h'
    rw [min_eq_right hup,max_eq_left hlow]
    constructor <;> linarith [hl.1,hl.2,hp.1]

theorem physicalLoss_transfer (m m' : Model) (y : Report) (η : ℝ)
    (hg : m.graph = m'.graph) (he : 0 ≤ η)
    (hd : ∀ i, |m.theta i-m'.theta i| ≤ η) :
    physicalLoss m y ≤ physicalLoss m' y + η := by
  unfold physicalLoss
  rw [hg]
  split
  · have hcoord (i : Fin 3) : |m.theta i-y.theta i| ≤ |m'.theta i-y.theta i|+η := by
      calc
        _ = |(m.theta i-m'.theta i)+(m'.theta i-y.theta i)| := by congr 1; ring
        _ ≤ |m.theta i-m'.theta i|+|m'.theta i-y.theta i| := abs_add_le _ _
        _ ≤ _ := by linarith [hd i]
    apply max_le
    · linarith [hcoord 0,le_max_left |m'.theta 0-y.theta 0| (max |m'.theta 1-y.theta 1| |m'.theta 2-y.theta 2|)]
    · apply max_le
      · have h1 := le_max_left |m'.theta 1-y.theta 1| |m'.theta 2-y.theta 2|
        have h2 := le_max_right |m'.theta 0-y.theta 0| (max |m'.theta 1-y.theta 1| |m'.theta 2-y.theta 2|)
        linarith [hcoord 1]
      · have h1 := le_max_right |m'.theta 1-y.theta 1| |m'.theta 2-y.theta 2|
        have h2 := le_max_right |m'.theta 0-y.theta 0| (max |m'.theta 1-y.theta 1| |m'.theta 2-y.theta 2|)
        linarith [hcoord 2]
  · linarith

/-- This is the core composition used by the full legal-table mesh transfer.
It is uniform over every persistent response table and every finite adaptive tree. -/
theorem native_tree_transfer (m m' : Model) (ρ η : ℝ)
    (p p' : Query → ℝ) (hm' : ∀ i, 0 ≤ m'.theta i ∧ m'.theta i ≤ 1)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hg : m.graph = m'.graph)
    (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1) (hp' : ∀ q, 0 ≤ p' q ∧ p' q ≤ 1)
    (hprob : ∀ q, |p q-p' q| ≤ ρ) (hm : ∀ i, |m.theta i-m'.theta i| ≤ η)
    (t : Tree Query Report) :
    risk p (physicalLoss m) t ≤ risk p' (physicalLoss m') t + η + (depth t : ℝ)*ρ :=
  risk_transfer_upper p p' (physicalLoss m) (physicalLoss m') ρ η hρ hp hp'
    (fun y => ⟨physicalLoss_nonneg m' y,physicalLoss_le_one m' y hm'⟩)
    hprob (fun y => physicalLoss_transfer m m' y η hg hη hm) t

#print axioms lo_diff_ordered
#print axioms lo_lipschitz
#print axioms hi_lipschitz
#print axioms project_in_interval
#print axioms projection_transfer
#print axioms physicalLoss_transfer
#print axioms native_tree_transfer


/-! Shared-history compiler: the finite induction is mechanized, with the
analytic path partition and compact-limit obligations tracked separately. -/
def splitPrior {I Q : Type} (p : I → Q → ℝ) (z : I → ℝ) (q : Q) (b : Bool) : I → ℝ :=
  fun i => z i * bitMass (p i q) b

def priorNonneg {I : Type} (z : I → ℝ) : Prop := ∀ i, 0 ≤ z i

theorem splitPrior_nonneg {I Q : Type} (p : I → Q → ℝ)
    (hp : ∀ i q, 0 ≤ p i q ∧ p i q ≤ 1) (z : I → ℝ)
    (hz : priorNonneg z) (q : Q) (b : Bool) : priorNonneg (splitPrior p z q b) := by
  intro i
  unfold splitPrior bitMass
  apply mul_nonneg (hz i)
  cases b <;> simp <;> linarith [(hp i q).1,(hp i q).2]

def pricedRisk {Q Y : Type} (p : Q → ℝ) (loss : Y → ℝ) (c : Q → ℝ) :
    Tree Q Y → ℝ
  | .leaf y => loss y
  | .read q a b => c q + (1-p q)*pricedRisk p loss c a + p q*pricedRisk p loss c b

def priceAt {I Q : Type} [Fintype I] (c : I → Q → ℝ)
    (z : I → ℝ) (q : Q) : ℝ := ∑ i, z i*c i q

def bval {I Q Y : Type} [Fintype I] (p : I → Q → ℝ)
    (loss : I → Y → ℝ) (c : I → Q → ℝ) :
    Tree Q Y → (I → ℝ) → ℝ
  | .leaf y, z => ∑ i, z i*loss i y
  | .read q a b, z =>
    priceAt c z q + bval p loss c a (splitPrior p z q false) +
      bval p loss c b (splitPrior p z q true)

theorem bval_actual_persistent_tree {I Q Y : Type} [Fintype I]
    (p : I → Q → ℝ) (loss : I → Y → ℝ) (c : I → Q → ℝ)
    (t : Tree Q Y) (z : I → ℝ) :
    bval p loss c t z = ∑ i, z i * pricedRisk (p i) (loss i) (c i) t := by
  induction t generalizing z with
  | leaf y => rfl
  | read q a b ha hb =>
    simp only [bval,ha,hb,priceAt,pricedRisk]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp [splitPrior,bitMass]
    ring

/-- If public envelopes obey the one-read inequalities, their finite compiler
constructs ONE observable decision tree per prior with deterministic cap.
The value is the actual expectation with a fixed response row for each world. -/
theorem finite_envelope_compiler {I Q Y : Type} [Fintype I]
    (p : I → Q → ℝ) (loss : I → Y → ℝ) (c : I → Q → ℝ)
    (hp : ∀ i q, 0 ≤ p i q ∧ p i q ≤ 1)
    (H : ℕ → (I → ℝ) → ℝ)
    (hbase : ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
      ∃ y : Y, (∑ i, z i * loss i y) ≤ H 0 z + e)
    (hstep : ∀ n z, priorNonneg z → ∀ e : ℝ, 0 < e →
      ∃ q : Q, priceAt c z q + H n (splitPrior p z q false) +
        H n (splitPrior p z q true) ≤ H (n+1) z + e) :
    ∀ n z, priorNonneg z → ∀ e : ℝ, 0 < e →
      ∃ t : Tree Q Y, depth t ≤ n ∧ bval p loss c t z ≤ H n z + e := by
  intro n
  induction n with
  | zero =>
    intro z hz e he
    obtain ⟨y,hy⟩ := hbase z hz e he
    exact ⟨.leaf y,by simp [depth],by simpa [bval] using hy⟩
  | succ n ih =>
    intro z hz e he
    have he' : 0 < e/3 := by linarith
    obtain ⟨q,hq⟩ := hstep n z hz (e/3) he'
    obtain ⟨a,ha,hav⟩ := ih (splitPrior p z q false)
      (splitPrior_nonneg p hp z hz q false) (e/3) he'
    obtain ⟨b,hb,hbv⟩ := ih (splitPrior p z q true)
      (splitPrior_nonneg p hp z hz q true) (e/3) he'
    refine ⟨.read q a b,?_,?_⟩
    · simp only [depth]
      have hm : max (depth a) (depth b) ≤ n := max_le ha hb
      omega
    · simp only [bval]
      linarith

/-- Local likelihood split at two outcome priors. No regularity or oracle
dependence is used in this algebraic endpoint implication. -/
def defic {Z : Type} (H : Z → ℝ) (z z0 z1 : Z) (price : ℝ) : ℝ :=
  H z - H z0 - H z1 - price

theorem compile_left_endpoint {Z : Type} (H0 H1 v : Z → ℝ) (z z0 z1 : Z)
    (price α e : ℝ) (ha : α ≤ 1) (hv : 0 ≤ v z0 + v z1)
    (hloc : α*v z-e ≤ defic H0 z z0 z1 price-(1-α)*(v z0+v z1))
    (hdom : H0 z-H1 z ≤ α*v z) :
    price+H0 z0+H0 z1 ≤ H1 z+e := by
  have hm := mul_nonneg (sub_nonneg.mpr ha) hv
  unfold defic at hloc
  linarith

theorem compile_right_endpoint {Z : Type} (H0 H1 v : Z → ℝ) (z z0 z1 : Z)
    (price α e : ℝ) (ha : 0 ≤ α) (hv : 0 ≤ v z)
    (hloc : α*v z-e ≤ defic H1 z z0 z1 price-(1-α)*(v z0+v z1))
    (hdom0 : H0 z0-H1 z0 ≤ (1-α)*v z0)
    (hdom1 : H0 z1-H1 z1 ≤ (1-α)*v z1) :
    price+H0 z0+H0 z1 ≤ H1 z+e := by
  have hm := mul_nonneg ha hv
  unfold defic at hloc
  linarith

/-- Bellman segment interpolation proves the local differential inequality
with α=1-s, once the common near-minimizer is chosen. -/
theorem bellman_segment_interpolation {Z : Type} (H0 H1 v : Z → ℝ)
    (z z0 z1 : Z) (price s e : ℝ) (hs : 0 ≤ s ∧ s ≤ 1)
    (hd0 : v z-e ≤ defic H0 z z0 z1 price)
    (hd1 : v z0+v z1-e ≤ defic H1 z z0 z1 price) :
    (1-s)*v z-e ≤
      defic (fun w => (1-s)*H0 w+s*H1 w) z z0 z1 price -
      s*(v z0+v z1) := by
  have h0 := mul_le_mul_of_nonneg_left hd0 (by linarith [hs.2] : 0 ≤ 1-s)
  have h1 := mul_le_mul_of_nonneg_left hd1 hs.1
  unfold defic at *
  dsimp
  nlinarith

#print axioms splitPrior_nonneg
#print axioms bval_actual_persistent_tree
#print axioms finite_envelope_compiler
#print axioms compile_left_endpoint
#print axioms compile_right_endpoint
#print axioms bellman_segment_interpolation

end
end O35Formal

