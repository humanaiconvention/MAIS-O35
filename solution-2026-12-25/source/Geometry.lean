import NativeCore
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace O35Formal
noncomputable section
/-! Arbitrary-family interval Helly and the native scaled MAX report cone. -/
theorem commonClosedInterval {I : Type} [Nonempty I] (l u : I → ℝ)
    (h : ∀ i j, l i ≤ u j) : ∃ p : ℝ, ∀ i, l i ≤ p ∧ p ≤ u i := by
  let i0 : I := Classical.choice ‹Nonempty I›
  have hb : BddAbove (Set.range l) := ⟨u i0,by
    rintro _ ⟨i,rfl⟩
    exact h i i0⟩
  refine ⟨sSup (Set.range l),?_⟩
  intro i
  constructor
  · exact le_csSup hb ⟨i,rfl⟩
  · apply csSup_le
    · exact ⟨l i0,⟨i0,rfl⟩⟩
    · rintro _ ⟨j,rfl⟩
      exact h j i

/-- Full-menu fibers: pairwise interval compatibility gives a single
persistent table on all rational labels, not a history-dependent table. -/
theorem commonPersistentTable {I Q : Type} [Nonempty I] (l u : I → Q → ℝ)
    (h : ∀ i j q, l i q ≤ u j q) : ∃ p : Q → ℝ, ∀ i q, l i q ≤ p q ∧ p q ≤ u i q := by
  classical
  have hq : ∀ q, ∃ p : ℝ, ∀ i, l i q ≤ p ∧ p ≤ u i q :=
    fun q => commonClosedInterval (fun i => l i q) (fun i => u i q) (fun i j => h i j q)
  choose p hp using hq
  exact ⟨p,fun i q => hp q i⟩

def diam3 (θ φ : Fin 3 → ℝ) : ℝ :=
  max |θ 0-φ 0| (max |θ 1-φ 1| |θ 2-φ 2|)

theorem coord_le_diam3 (θ φ : Fin 3 → ℝ) (k : Fin 3) :
    |θ k-φ k| ≤ diam3 θ φ := by
  unfold diam3
  fin_cases k
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem diam3_nonneg (θ φ : Fin 3 → ℝ) : 0 ≤ diam3 θ φ :=
  le_trans (abs_nonneg _) (coord_le_diam3 θ φ 0)

theorem diam3_self (θ : Fin 3 → ℝ) : diam3 θ θ = 0 := by simp [diam3]

theorem diam3_triangle (θ φ ψ : Fin 3 → ℝ) :
    diam3 θ ψ ≤ diam3 θ φ + diam3 φ ψ := by
  have hc (i : Fin 3) : |θ i-ψ i| ≤ diam3 θ φ + diam3 φ ψ := by
    calc
      _ = |(θ i-φ i)+(φ i-ψ i)| := by congr 1; ring
      _ ≤ |θ i-φ i|+|φ i-ψ i| := abs_add_le _ _
      _ ≤ _ := add_le_add (coord_le_diam3 θ φ i) (coord_le_diam3 φ ψ i)
  exact max_le (hc 0) (max_le (hc 1) (hc 2))

theorem diam3_symm (θ φ : Fin 3 → ℝ) : diam3 θ φ = diam3 φ θ := by
  simp [diam3,abs_sub_comm]

theorem diam3_le_one (θ φ : Fin 3 → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hφ : ∀ i, 0 ≤ φ i ∧ φ i ≤ 1) :
    diam3 θ φ ≤ 1 := by
  have h (i : Fin 3) : |θ i-φ i| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hθ i).1,(hθ i).2,(hφ i).1,(hφ i).2]
  exact max_le (h 0) (max_le (h 1) (h 2))

theorem scaled_coordinate_intersection {I : Type} [Nonempty I]
    (c r : I → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ w) (hr : ∀ i, 0 ≤ r i)
    (hp : ∀ i j, |c i-c j| ≤ r i+r j) :
    ∃ x : ℝ, (0 ≤ x ∧ x ≤ w) ∧ ∀ i, |x-c i| ≤ r i := by
  have h : ∀ i j, c i-r i ≤ c j+r j := by
    intro i j
    have h' := (abs_le.mp (hp i j)).2
    linarith
  obtain ⟨x,hx⟩ := commonClosedInterval (fun i => c i-r i) (fun i => c i+r i) h
  refine ⟨project 0 w x,project_in_interval 0 w x hw,?_⟩
  intro i
  rw [abs_le]
  have hlo : c i-r i ≤ project 0 w x := by
    unfold project
    exact le_trans (le_min (by linarith [(hc i).2,hr i]) (hx i).1) (le_max_right _ _)
  have hhi : project 0 w x ≤ c i+r i := by
    unfold project
    exact max_le (add_nonneg (hc i).1 (hr i)) (le_trans (min_le_right _ _) (hx i).2)
  constructor <;> linarith

def scaledReportLoss (w : ℝ) (y θ : Fin 3 → ℝ) : ℝ :=
  1-w + diam3 y (fun k => w*θ k)

/-- Mixed-graph conditional report perspective. A single scaled physical
coordinate report exists iff all same-graph pair inequalities hold. -/
theorem physical_pair_cone {I : Type} [Nonempty I] (θ : I → Fin 3 → ℝ)
    (t : I → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hθ : ∀ i k, 0 ≤ θ i k ∧ θ i k ≤ 1) :
    (∀ i j, 2-(2-diam3 (θ i) (θ j))*w ≤ t i+t j) ↔
    ∃ y : Fin 3 → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ w) ∧
      ∀ i, scaledReportLoss w y (θ i) ≤ t i := by
  constructor
  · intro hp
    let r := fun i => t i-1+w
    have hr : ∀ i, 0 ≤ r i := by
      intro i
      have h := hp i i
      rw [diam3_self] at h
      dsimp [r]
      linarith
    have hcoords : ∀ k : Fin 3, ∃ x : ℝ, (0 ≤ x ∧ x ≤ w) ∧
        ∀ i, |x-w*θ i k| ≤ r i := by
      intro k
      apply scaled_coordinate_intersection (fun i => w*θ i k) r w hw
      · intro i
        exact ⟨mul_nonneg hw (hθ i k).1,by simpa using mul_le_mul_of_nonneg_left (hθ i k).2 hw⟩
      · exact hr
      · intro i j
        have hd := mul_le_mul_of_nonneg_right (coord_le_diam3 (θ i) (θ j) k) hw
        have h := hp i j
        have he : w*θ i k-w*θ j k = w*(θ i k-θ j k) := by ring
        rw [he,abs_mul,abs_of_nonneg hw]
        dsimp [r]
        nlinarith
    choose y hy using hcoords
    refine ⟨y,fun k => (hy k).1,?_⟩
    intro i
    have hd : diam3 y (fun k => w*θ i k) ≤ r i :=
      max_le ((hy 0).2 i) (max_le ((hy 1).2 i) ((hy 2).2 i))
    unfold scaledReportLoss
    dsimp [r] at hd
    linarith
  · rintro ⟨y,hy,h⟩ i j
    have hi := h i
    have hj := h j
    unfold scaledReportLoss at hi hj
    have hc (k : Fin 3) : w*|θ i k-θ j k| ≤ t i+t j-2+2*w := by
      have he : w*(θ i k-θ j k) = (w*θ i k-y k)+(y k-w*θ j k) := by ring
      calc
        _ = |w*(θ i k-θ j k)| := by rw [abs_mul,abs_of_nonneg hw]
        _ = |(w*θ i k-y k)+(y k-w*θ j k)| := by rw [he]
        _ ≤ |w*θ i k-y k|+|y k-w*θ j k| := abs_add_le _ _
        _ ≤ _ := by
          have hki := coord_le_diam3 y (fun k => w*θ i k) k
          have hkj := coord_le_diam3 y (fun k => w*θ j k) k
          rw [abs_sub_comm (w*θ i k) (y k)]
          linarith
    have hmax : w*diam3 (θ i) (θ j) ≤ t i+t j-2+2*w := by
      unfold diam3
      rcases le_total |θ i 0-θ j 0| (max |θ i 1-θ j 1| |θ i 2-θ j 2|) with h0|h0
      · rw [max_eq_right h0]
        rcases le_total |θ i 1-θ j 1| |θ i 2-θ j 2| with h1|h1
        · rw [max_eq_right h1]; exact hc 2
        · rw [max_eq_left h1]; exact hc 1
      · rw [max_eq_left h0]; exact hc 0
    nlinarith

/-- Algebra of the exact mixed-graph ambiguity floor:
a=1-r0 and b=1-r1. -/
theorem mixed_radius_minimum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧
      max (1-w*a) (1-(1-w)*b) = 1-a*b/(a+b) ∧
      ∀ v : ℝ, 1-a*b/(a+b) ≤ max (1-v*a) (1-(1-v)*b) := by
  have hab : 0 < a+b := add_pos ha hb
  let w := b/(a+b)
  have hw0 : 0 ≤ w := div_nonneg hb.le hab.le
  have hw1 : w ≤ 1 := (div_le_iff₀ hab).2 (by linarith)
  have hwa : w*a = a*b/(a+b) := by dsimp [w]; ring
  have hwb : (1-w)*b = a*b/(a+b) := by dsimp [w]; field_simp; ring
  refine ⟨w,hw0,hw1,?_,?_⟩
  · rw [hwa,hwb,max_self]
  · intro v
    rcases le_total v w with h|h
    · have h' := mul_le_mul_of_nonneg_right h ha.le
      exact le_trans (by linarith) (le_max_left _ _)
    · have h' : 1-v ≤ 1-w := by linarith
      have h'' := mul_le_mul_of_nonneg_right h' hb.le
      exact le_trans (by linarith) (le_max_right _ _)

def graphIndicator (g : Graph) (y : Report) : ℝ := if y.graph=g then 1 else 0

theorem physical_pair_loss (m m' : Model) (y : Report)
    (hg : m.graph=m'.graph) :
    2-(2-diam3 m.theta m'.theta)*graphIndicator m.graph y ≤
      physicalLoss m y+physicalLoss m' y := by
  unfold physicalLoss graphIndicator
  rw [← hg]
  by_cases hy : y.graph=m.graph
  · have hy' : m.graph=y.graph := hy.symm
    simp only [if_pos hy,if_pos hy',mul_one]
    have h := diam3_triangle m.theta y.theta m'.theta
    rw [diam3_symm y.theta m'.theta] at h
    unfold diam3 at h ⊢
    linarith
  · have hy' : ¬m.graph=y.graph := fun h => hy h.symm
    simp only [if_neg hy,if_neg hy',mul_zero,sub_zero]
    norm_num

/-- The same observation law forces the physical pair constraint after any
cap, even when the query choice changes with earlier observed bits. -/
theorem compatible_pair_risk {Q : Type} (p : Q → ℝ) (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1)
    (m m' : Model) (hg : m.graph=m'.graph) (t : Tree Q Report) :
    2-(2-diam3 m.theta m'.theta)*risk p (graphIndicator m.graph) t ≤
      risk p (physicalLoss m) t + risk p (physicalLoss m') t := by
  induction t with
  | leaf y => exact physical_pair_loss m m' y hg
  | read q a b ha hb =>
    have h0 : 0 ≤ 1-p q := by linarith [(hp q).2]
    have h1 : 0 ≤ p q := (hp q).1
    have ha' := mul_le_mul_of_nonneg_left ha h0
    have hb' := mul_le_mul_of_nonneg_left hb h1
    simp only [risk]
    nlinarith

#print axioms commonClosedInterval
#print axioms commonPersistentTable
#print axioms coord_le_diam3
#print axioms diam3_triangle
#print axioms diam3_symm
#print axioms diam3_le_one
#print axioms scaled_coordinate_intersection
#print axioms physical_pair_cone
#print axioms mixed_radius_minimum
#print axioms physical_pair_loss
#print axioms compatible_pair_risk


/-! Shared-table lower bound for private finite randomizations. -/
def mixtureRisk {J Q Y : Type} [Fintype J] (w : J → ℝ) (ts : J → Tree Q Y)
    (p : Q → ℝ) (l : Y → ℝ) : ℝ := ∑ j, w j * risk p l (ts j)

theorem mixture_risk_bounds {J Q Y : Type} [Fintype J] (w : J → ℝ) (ts : J → Tree Q Y)
    (p : Q → ℝ) (l : Y → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1) (hl : ∀ y, 0 ≤ l y ∧ l y ≤ 1) :
    0 ≤ mixtureRisk w ts p l ∧ mixtureRisk w ts p l ≤ 1 := by
  unfold mixtureRisk
  constructor
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (risk_bounds p l hp hl (ts j)).1)
  · rw [← hs]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left (risk_bounds p l hp hl (ts j)).2 (hw j))

theorem compatible_pair_mixture {J Q : Type} [Fintype J] (w : J → ℝ) (ts : J → Tree Q Report)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j=1)
    (p : Q → ℝ) (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1) (m m' : Model) (hg : m.graph=m'.graph) :
    2-(2-diam3 m.theta m'.theta)*mixtureRisk w ts p (graphIndicator m.graph) ≤
      mixtureRisk w ts p (physicalLoss m)+mixtureRisk w ts p (physicalLoss m') := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (compatible_pair_risk p hp m m' hg (ts j)) (hw j))
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  have hL : ∑ j, w j*2 = 2 := by rw [← Finset.sum_mul,hs,one_mul]
  have hR : ∑ j, w j*((2-diam3 m.theta m'.theta)*risk p (graphIndicator m.graph) (ts j)) =
      (2-diam3 m.theta m'.theta)*mixtureRisk w ts p (graphIndicator m.graph) := by
    unfold mixtureRisk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- factor the shared graph-mass coefficient, not individual-coordinate errors
  rw [hL,hR] at h
  exact h

theorem graphIndicator_bounds (g : Graph) (y : Report) :
    0 ≤ graphIndicator g y ∧ graphIndicator g y ≤ 1 := by
  unfold graphIndicator
  split <;> norm_num

theorem same_graph_floor_lower {J Q : Type} [Fintype J] (w : J → ℝ) (ts : J → Tree Q Report)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j=1)
    (p : Q → ℝ) (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1)
    (m m' : Model) (hg : m.graph=m'.graph)
    (hm : ∀ i, 0 ≤ m.theta i ∧ m.theta i ≤ 1)
    (hm' : ∀ i, 0 ≤ m'.theta i ∧ m'.theta i ≤ 1)
    (ε : ℝ) (h0 : mixtureRisk w ts p (physicalLoss m) ≤ ε)
    (h1 : mixtureRisk w ts p (physicalLoss m') ≤ ε) :
    diam3 m.theta m'.theta/2 ≤ ε := by
  have h := compatible_pair_mixture w ts hw hs p hp m m' hg
  have hmass := (mixture_risk_bounds w ts p (graphIndicator m.graph) hw hs hp
    (graphIndicator_bounds m.graph)).2
  have hd := diam3_le_one m.theta m'.theta hm hm'
  have hmul := mul_le_mul_of_nonneg_left hmass (by linarith : 0 ≤ 2-diam3 m.theta m'.theta)
  nlinarith

theorem opposite_graphIndicator (g g' : Graph) (h : g≠g') (y : Report) :
    graphIndicator g y+graphIndicator g' y=1 := by
  cases g <;> cases g' <;> cases hy : y.graph <;> simp_all [graphIndicator]

theorem opposite_graph_mass {Q : Type} (p : Q → ℝ) (g g' : Graph) (h : g≠g')
    (t : Tree Q Report) : risk p (graphIndicator g) t+risk p (graphIndicator g') t=1 := by
  induction t with
  | leaf y => exact opposite_graphIndicator g g' h y
  | read q a b ha hb =>
    simp only [risk]
    calc
      _ = (1-p q)*(risk p (graphIndicator g) a+risk p (graphIndicator g') a) +
        p q*(risk p (graphIndicator g) b+risk p (graphIndicator g') b) := by ring
      _ = 1 := by rw [ha,hb]; ring

theorem opposite_mixture_graph_mass {J Q : Type} [Fintype J] (w : J → ℝ)
    (ts : J → Tree Q Report) (hs : ∑ j, w j=1)
    (p : Q → ℝ) (g g' : Graph) (h : g≠g') :
    mixtureRisk w ts p (graphIndicator g)+mixtureRisk w ts p (graphIndicator g')=1 := by
  unfold mixtureRisk
  rw [← Finset.sum_add_distrib,← hs]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add,opposite_graph_mass p g g' h (ts j),mul_one]

/-- Mixed four-witness exact radius lower for one shared table.
No coordinate-wise confidence or fixed query panel is assumed. -/
theorem mixed_four_witness_floor {J Q : Type} [Fintype J] (w : J → ℝ) (ts : J → Tree Q Report)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j=1)
    (p : Q → ℝ) (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1)
    (m0 n0 m1 n1 : Model) (h0 : m0.graph=n0.graph) (h1 : m1.graph=n1.graph)
    (hg : m0.graph≠m1.graph)
    (ha : diam3 m0.theta n0.theta < 2) (hb : diam3 m1.theta n1.theta < 2)
    (ε : ℝ)
    (hm0 : mixtureRisk w ts p (physicalLoss m0) ≤ ε)
    (hn0 : mixtureRisk w ts p (physicalLoss n0) ≤ ε)
    (hm1 : mixtureRisk w ts p (physicalLoss m1) ≤ ε)
    (hn1 : mixtureRisk w ts p (physicalLoss n1) ≤ ε) :
    1-(1-diam3 m0.theta n0.theta/2)*(1-diam3 m1.theta n1.theta/2)/
      (2-diam3 m0.theta n0.theta/2-diam3 m1.theta n1.theta/2) ≤ ε := by
  let a := 1-diam3 m0.theta n0.theta/2
  let b := 1-diam3 m1.theta n1.theta/2
  let v := mixtureRisk w ts p (graphIndicator m0.graph)
  let v' := mixtureRisk w ts p (graphIndicator m1.graph)
  have hp0 := compatible_pair_mixture w ts hw hs p hp m0 n0 h0
  have hp1 := compatible_pair_mixture w ts hw hs p hp m1 n1 h1
  have hmass : v+v'=1 := opposite_mixture_graph_mass w ts hs p m0.graph m1.graph hg
  have hv' : v'=1-v := by linarith
  have hA : 1-v*a ≤ ε := by
    dsimp [v,a]
    nlinarith
  have hB' : 1-v'*b ≤ ε := by
    dsimp [v',b]
    nlinarith
  have hB : 1-(1-v)*b ≤ ε := by simpa only [hv'] using hB'
  have hap : 0 < a := by dsimp [a]; linarith
  have hbp : 0 < b := by dsimp [b]; linarith
  obtain ⟨v0,_,_,_,hmin⟩ := mixed_radius_minimum a b hap hbp
  have hc : 1-a*b/(a+b) ≤ ε := le_trans (hmin v) (max_le hA hB)
  have he : a+b=2-diam3 m0.theta n0.theta/2-diam3 m1.theta n1.theta/2 := by
    dsimp [a,b]; ring
  rw [he] at hc
  exact hc

#print axioms diam3_nonneg
#print axioms diam3_self
#print axioms mixture_risk_bounds
#print axioms compatible_pair_mixture
#print axioms graphIndicator_bounds
#print axioms same_graph_floor_lower
#print axioms opposite_graphIndicator
#print axioms opposite_graph_mass
#print axioms opposite_mixture_graph_mass
#print axioms mixed_four_witness_floor


end
end O35Formal

