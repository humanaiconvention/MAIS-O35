import FullTrees
import CompactLimit

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace O35Formal
noncomputable section

/-- Idle is an analyst-side fair coin and consumes no actual read. Every
non-idle label is an original rational mixture of the 16 profiles. -/
abbrev NativeLabel := Option Query
instance nativeLabelTopology : TopologicalSpace NativeLabel := ⊥
instance nativeLabelDiscrete : DiscreteTopology NativeLabel := ⟨rfl⟩
instance : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))

abbrev NativeReportSpace := Bool × (Fin 3 → Set.Icc (0 : ℝ) 1)

def graphOfBit (b : Bool) : Graph := if b then .xy else .yx

def reportOf (y : NativeReportSpace) : Report where
  graph := graphOfBit y.1
  theta := fun i => (y.2 i : ℝ)
  valid := fun i => (y.2 i).2

def nativeReportLoss (m : Model) (y : NativeReportSpace) : ℝ :=
  physicalLoss m (reportOf y)

theorem nativeReportLoss_continuous (m : Model) : Continuous (nativeReportLoss m) := by
  let a : Bool → ℝ := fun b => if m.graph=graphOfBit b then 1 else 0
  have ha : Continuous a := continuous_of_discreteTopology
  have hc : Continuous (fun y : NativeReportSpace => a y.1) := ha.comp continuous_fst
  have hcoord (i : Fin 3) :
      Continuous (fun y : NativeReportSpace => |m.theta i-(y.2 i : ℝ)|) := by
    have h : Continuous (fun y : NativeReportSpace => (y.2 i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    exact continuous_abs.comp (continuous_const.sub h)
  have hdiam : Continuous (fun y : NativeReportSpace =>
      max |m.theta 0-(y.2 0 : ℝ)| (max |m.theta 1-(y.2 1 : ℝ)| |m.theta 2-(y.2 2 : ℝ)|)) :=
    (hcoord 0).max ((hcoord 1).max (hcoord 2))
  have heq : nativeReportLoss m = fun y : NativeReportSpace =>
      1-a y.1+a y.1*max |m.theta 0-(y.2 0 : ℝ)|
        (max |m.theta 1-(y.2 1 : ℝ)| |m.theta 2-(y.2 2 : ℝ)|) := by
    funext y
    unfold nativeReportLoss physicalLoss reportOf a
    split <;> simp_all
  rw [heq]
  exact (continuous_const.sub hc).add (hc.mul hdiam)

def nativeLabelMean {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) : NativeLabel → ℝ
  | none => 1/2
  | some q => w.observed q

theorem nativeLabelMean_bounds {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (hz : 0 ≤ ζ ∧ ζ < 1/2) :
    ∀ q, 0 ≤ nativeLabelMean w q ∧ nativeLabelMean w q ≤ 1 := by
  intro q; cases q
  · norm_num [nativeLabelMean]
  · exact w.observed_bounds hz _

abbrev NativePurePolicy (n : ℕ) := FullTree NativeLabel NativeReportSpace n

instance nativePurePolicyMeasurable (n : ℕ) : MeasurableSpace (NativePurePolicy n) := borel _
instance nativePurePolicyBorel (n : ℕ) : BorelSpace (NativePurePolicy n) := ⟨rfl⟩

def nativeFullRisk {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (n : ℕ) (t : NativePurePolicy n) : ℝ :=
  fullRisk (nativeLabelMean w) (nativeReportLoss w.truth) n t

theorem nativeFullRisk_continuous {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (n : ℕ) : Continuous (nativeFullRisk w n) :=
  continuous_fullRisk (nativeLabelMean w) (nativeReportLoss w.truth)
    continuous_of_discreteTopology (nativeReportLoss_continuous w.truth) n

theorem nativeFullRisk_bounds {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (n : ℕ) (t : NativePurePolicy n) :
    0 ≤ nativeFullRisk w n t ∧ nativeFullRisk w n t ≤ 1 := by
  rw [nativeFullRisk,fullRisk_eq_tree]
  exact risk_bounds (nativeLabelMean w) (nativeReportLoss w.truth)
    (nativeLabelMean_bounds w hz)
    (fun y => ⟨physicalLoss_nonneg w.truth (reportOf y),
      physicalLoss_le_one w.truth (reportOf y) (admissible_truth lam w.truth hlam w.margin)⟩)
    (fullToTree n t)

def nativeRiskBCF {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (n : ℕ) : BoundedContinuousFunction (NativePurePolicy n) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (nativeFullRisk w n)
    (nativeFullRisk_continuous w n) 1 (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds w hlam hz n t).1]
      exact (nativeFullRisk_bounds w hlam hz n t).2)

/-- The exact O35 estimator quantifies over a privately randomized full tree,
where each real node is an original rational intervention and each leaf
returns one physical graph and three CPT entries. -/
abbrev NativePolicy (n : ℕ) := ProbabilityMeasure (NativePurePolicy n)

def nativeExpectedRisk {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (n : ℕ) (μ : NativePolicy n) : ℝ :=
  ∫ t, nativeFullRisk w n t ∂(μ : Measure (NativePurePolicy n))

def nativeFeasible (lam δ ζ : ℝ) (u : Utility) (K : Set Model) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ μ : NativePolicy n, ∀ w : World lam δ ζ u K, nativeExpectedRisk w n μ ≤ ε

/-- Probability theory now closes the exact-target limit uniformly over
arbitrary legal native worlds, if the already-specified gauge tail class
contains the finite-world policies. No cardinality restriction on K or its
persistent response tables. -/
theorem native_uniform_tight_limit (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (C : ℕ → Set (NativePurePolicy n)) (a : ℕ → ℝ≥0)
    (ha : Tendsto a atTop (𝓝 0)) (hC : ∀ j, IsCompact (C j)) (hm : Monotone C)
    (hfin : ∀ S : Finset (World lam δ ζ u K), ∀ e : ℝ, 0 < e →
      ∃ μ : NativePolicy n, (∀ j, μ (C j)ᶜ ≤ a j) ∧
        ∀ w ∈ S, nativeExpectedRisk w n μ ≤ ε+e) :
    nativeFeasible lam δ ζ u K ε n := by
  obtain ⟨μ,_,h⟩ := compact_probability_fip C a ha hC hm
    (fun w : World lam δ ζ u K => nativeRiskBCF w hlam hz n) (fun _ => ε) (by exact hfin)
  exact ⟨μ,by intro w; simpa [nativeExpectedRisk,nativeRiskBCF,BoundedContinuousFunction.ofNormedAddCommGroup] using h w⟩

#print axioms nativeReportLoss_continuous
#print axioms nativeLabelMean_bounds
#print axioms nativeFullRisk_continuous
#print axioms nativeFullRisk_bounds
#print axioms native_uniform_tight_limit
end
end O35Formal

