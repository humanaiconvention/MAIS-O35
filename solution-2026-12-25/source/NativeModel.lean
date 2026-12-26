import Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace O35Formal
noncomputable section

def Utility := Bool → Fin 2 → Fin 2 → ℝ
def gap (u : Utility) (x y : Fin 2) : ℝ := u true x y-u false x y

def utilityAdmissible (lam : ℝ) (u : Utility) : Prop :=
  (∀ d x y, 0 ≤ u d x y ∧ u d x y ≤ 1) ∧
  (∀ x y, lam ≤ |gap u x y|) ∧
  (∃ x y, 0 < gap u x y) ∧ (∃ x y, gap u x y < 0) ∧
  (∃ y, lam ≤ |gap u 1 y-gap u 0 y|) ∧
  (∃ x, lam ≤ |gap u x 1-gap u x 0|)

theorem utility_gap_bounds (lam : ℝ) (u : Utility) (hu : utilityAdmissible lam u) :
    ∀ x y, -1 ≤ gap u x y ∧ gap u x y ≤ 1 := by
  intro x y
  unfold gap
  constructor <;> linarith [(hu.1 true x y).1,(hu.1 true x y).2,
    (hu.1 false x y).1,(hu.1 false x y).2]

def physicalTruth (m : Model) : Prop := ∀ k, 0 ≤ m.theta k ∧ m.theta k ≤ 1

theorem admissible_truth (lam : ℝ) (m : Model) (hlam : 0 ≤ lam) (hm : admissible lam m) :
    physicalTruth m := by
  intro k
  exact ⟨le_trans hlam (hm.1 k).1,by linarith [(hm.1 k).2]⟩

theorem op_bounds (p : ℝ) (j : Fin 4) (hp : 0 ≤ p ∧ p ≤ 1) :
    0 ≤ Op p j ∧ Op p j ≤ 1 := by
  unfold Op
  split
  · exact hp
  · split
    · constructor <;> linarith [hp.1,hp.2]
    · split <;> norm_num

theorem op_lipschitz (p p' : ℝ) (j : Fin 4) :
    |Op p j-Op p' j| ≤ |p-p'| := by
  unfold Op
  split
  · rfl
  · split
    · have he : 1-p-(1-p') = -(p-p') := by ring
      rw [he,abs_neg]
    · split <;> simp

def profileTable (m : Model) (i j : Fin 4) (k : Fin 3) : ℝ :=
  let r := if m.graph = Graph.xy then i else j
  let c := if m.graph = Graph.xy then j else i
  if k=0 then Op (m.theta 0) r else Op (m.theta k) c

def profileTree : Tree (Fin 3) (Bool × Bool) :=
  .read 0 (.read 1 (.leaf (false,false)) (.leaf (false,true)))
    (.read 2 (.leaf (true,false)) (.leaf (true,true)))

def profileLoss (g : Fin 2 → Fin 2 → ℝ) (gr : Graph) (b : Bool × Bool) : ℝ :=
  (1+(if gr=Graph.xy then g (bitIndex b.1) (bitIndex b.2)
    else g (bitIndex b.2) (bitIndex b.1)))/2

theorem profile_table_bounds (m : Model) (i j : Fin 4) (hm : physicalTruth m) :
    ∀ k, 0 ≤ profileTable m i j k ∧ profileTable m i j k ≤ 1 := by
  intro k
  unfold profileTable
  dsimp
  split <;> apply op_bounds <;> exact hm _

theorem profile_table_lipschitz (m m' : Model) (i j : Fin 4) (η : ℝ)
    (hg : m.graph=m'.graph) (hm : ∀ k, |m.theta k-m'.theta k| ≤ η) :
    ∀ k, |profileTable m i j k-profileTable m' i j k| ≤ η := by
  intro k
  unfold profileTable
  dsimp
  rw [hg]
  split
  · exact le_trans (op_lipschitz _ _ _) (hm 0)
  · exact le_trans (op_lipschitz _ _ _) (hm k)

theorem profile_loss_bounds (g : Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x y, -1 ≤ g x y ∧ g x y ≤ 1) (gr : Graph) :
    ∀ b, 0 ≤ profileLoss g gr b ∧ profileLoss g gr b ≤ 1 := by
  intro b
  unfold profileLoss
  split <;> constructor <;> linarith [(hg (bitIndex b.1) (bitIndex b.2)).1,
    (hg (bitIndex b.1) (bitIndex b.2)).2,(hg (bitIndex b.2) (bitIndex b.1)).1,
    (hg (bitIndex b.2) (bitIndex b.1)).2]

/-- The 16 native interventional score polynomials are precisely a two-level
physical binary tree expectation, with the parent value intervened before the
child mechanism is evaluated. -/
theorem score_as_tree (g : Fin 2 → Fin 2 → ℝ) (m : Model) (i j : Fin 4) :
    score g m i j =
      2*risk (profileTable m i j) (profileLoss g m.graph) profileTree-1 := by
  cases hm : m.graph <;>
    simp [score,profileTable,profileLoss,profileTree,risk,bitMass,childParam,bitIndex,
      hm] <;> ring

theorem native_score_bounds (g : Fin 2 → Fin 2 → ℝ) (m : Model) (i j : Fin 4)
    (hm : physicalTruth m) (hg : ∀ x y, -1 ≤ g x y ∧ g x y ≤ 1) :
    -1 ≤ score g m i j ∧ score g m i j ≤ 1 := by
  rw [score_as_tree]
  have h := risk_bounds (profileTable m i j) (profileLoss g m.graph)
    (profile_table_bounds m i j hm) (profile_loss_bounds g hg m.graph) profileTree
  constructor <;> linarith [h.1,h.2]

theorem native_score_lipschitz (g : Fin 2 → Fin 2 → ℝ) (m m' : Model) (i j : Fin 4)
    (hm : physicalTruth m) (hm' : physicalTruth m')
    (hgap : ∀ x y, -1 ≤ g x y ∧ g x y ≤ 1) (hg : m.graph=m'.graph)
    (η : ℝ) (hη : 0 ≤ η) (hd : ∀ k, |m.theta k-m'.theta k| ≤ η) :
    |score g m i j-score g m' i j| ≤ 4*η := by
  have hp := profile_table_bounds m i j hm
  have hp' := profile_table_bounds m' i j hm'
  have hl := profile_loss_bounds g hgap m.graph
  have htable := profile_table_lipschitz m m' i j η hg hd
  have htable' : ∀ k, |profileTable m' i j k-profileTable m i j k| ≤ η := by
    intro k
    rw [abs_sub_comm]
    exact htable k
  have h0 := risk_transfer_upper (profileTable m i j) (profileTable m' i j)
    (profileLoss g m.graph) (profileLoss g m.graph) η 0 hη hp hp' hl htable
    (fun _ => by linarith) profileTree
  have h1 := risk_transfer_upper (profileTable m' i j) (profileTable m i j)
    (profileLoss g m.graph) (profileLoss g m.graph) η 0 hη hp' hp hl htable'
    (fun _ => by linarith) profileTree
  have hdepth : depth profileTree = 2 := by decide
  rw [hdepth] at h0 h1
  norm_num at h0 h1
  rw [score_as_tree,score_as_tree,← hg]
  rw [abs_le]
  constructor <;> linarith

theorem query_weight_nonneg (q : Query) (i j : Fin 4) : 0 ≤ (q.w i j : ℝ) := by
  exact_mod_cast q.nonneg i j

theorem query_weight_sum (q : Query) : ∑ i, ∑ j, (q.w i j : ℝ) = 1 := by
  calc
    _ = (Rat.castHom ℝ) (∑ i, ∑ j, q.w i j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum]
      rfl
    _ = 1 := by rw [q.sum_one,map_one]

theorem queryScore_truth_lipschitz (g : Fin 2 → Fin 2 → ℝ) (m m' : Model) (q : Query)
    (hm : physicalTruth m) (hm' : physicalTruth m')
    (hgap : ∀ x y, -1 ≤ g x y ∧ g x y ≤ 1) (hg : m.graph=m'.graph)
    (η : ℝ) (hη : 0 ≤ η) (hd : ∀ k, |m.theta k-m'.theta k| ≤ η) :
    |queryScore g m q-queryScore g m' q| ≤ 4*η := by
  have hloc (i j : Fin 4) := native_score_lipschitz g m m' i j hm hm' hgap hg η hη hd
  have hsum : ∑ i, ∑ j, (q.w i j : ℝ)*(4*η) = 4*η := by
    simp only [← Finset.sum_mul,query_weight_sum,one_mul]
  have hupper : queryScore g m q-queryScore g m' q ≤ 4*η := by
    unfold queryScore
    rw [← Finset.sum_sub_distrib,← hsum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hloc i j)).2 (query_weight_nonneg q i j)
  have hlower : -(4*η) ≤ queryScore g m q-queryScore g m' q := by
    have hsum' : ∑ i, ∑ j, (q.w i j : ℝ)*(-(4*η)) = -(4*η) := by
      simp only [← Finset.sum_mul,query_weight_sum,one_mul]
    unfold queryScore
    rw [← Finset.sum_sub_distrib,← hsum']
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hloc i j)).1 (query_weight_nonneg q i j)
  exact abs_le.mpr ⟨hlower,hupper⟩

/-- This is a native world on K; the whole clean response table is chosen
before any observation or analyst randomization. -/
structure World (lam δ ζ : ℝ) (u : Utility) (K : Set Model) where
  truth : Model
  in_locus : truth ∈ K
  margin : admissible lam truth
  clean : Query → ℝ
  probability : ∀ q, 0 ≤ clean q ∧ clean q ≤ 1
  legal : ∀ q, regret (queryScore (gap u) truth q) (clean q) ≤ δ

def World.observed {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (q : Query) : ℝ := corrupt ζ (w.clean q)

theorem World.observed_bounds {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (hz : 0 ≤ ζ ∧ ζ < 1/2) (q : Query) :
    0 ≤ w.observed q ∧ w.observed q ≤ 1 := by
  have hn : 0 ≤ 1-2*ζ := by linarith [hz.2]
  have hp := w.probability q
  unfold World.observed corrupt
  constructor
  · exact add_nonneg hz.1 (mul_nonneg hn hp.1)
  · have h := mul_le_mul_of_nonneg_left hp.2 hn
    linarith [hz.1]

theorem World.legal_observed_interval {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (hδ : 0 ≤ δ) (hz : ζ < 1/2) (q : Query) :
    corrupt ζ (lo δ (queryScore (gap u) w.truth q)) ≤ w.observed q ∧
    w.observed q ≤ corrupt ζ (hi δ (queryScore (gap u) w.truth q)) :=
  (corrupt_interval ζ _ _ (w.clean q) hz).1
    ((legal_iff_interval δ _ (w.clean q) hδ (w.probability q)).1 (w.legal q))

def nativeRisk {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (t : Tree Query Report) : ℝ :=
  risk w.observed (physicalLoss w.truth) t

theorem nativeRisk_bounds {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (t : Tree Query Report) :
    0 ≤ nativeRisk w t ∧ nativeRisk w t ≤ 1 :=
  risk_bounds w.observed (physicalLoss w.truth) (w.observed_bounds hz)
    (fun y => ⟨physicalLoss_nonneg w.truth y,physicalLoss_le_one w.truth y
      (admissible_truth lam w.truth hlam w.margin)⟩) t

#print axioms utility_gap_bounds
#print axioms admissible_truth
#print axioms op_bounds
#print axioms op_lipschitz
#print axioms profile_table_bounds
#print axioms profile_table_lipschitz
#print axioms profile_loss_bounds
#print axioms score_as_tree
#print axioms native_score_bounds
#print axioms native_score_lipschitz
#print axioms query_weight_nonneg
#print axioms query_weight_sum
#print axioms queryScore_truth_lipschitz
#print axioms World.observed_bounds
#print axioms World.legal_observed_interval
#print axioms nativeRisk_bounds
end
end O35Formal

