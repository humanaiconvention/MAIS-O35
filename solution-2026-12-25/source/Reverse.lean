import Bellman
import GaugeExist
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace O35Formal
noncomputable section

theorem nativeConstraint_integrable {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (n : ℕ) (μ : NativePolicy n)
    (hcost : (∫⁻ t, ENNReal.ofReal (fairCost c n t) ∂(μ : Measure (NativePurePolicy n))) ≤ 1) :
    ∀ i : Option ↥S, Integrable (fun t => nativeConstraint (S:=S) c t i) (μ : Measure (NativePurePolicy n)) := by
  intro i
  cases i with
  | none =>
    change Integrable (fairCost c n) (μ : Measure (NativePurePolicy n))
    refine ⟨(continuous_fairCost c continuous_of_discreteTopology n).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (fun t : NativePurePolicy n => ‖fairCost c n t‖ₑ) = (fun t : NativePurePolicy n => ENNReal.ofReal (fairCost c n t)) := by
      funext t
      exact Real.enorm_eq_ofReal (fairCost_nonneg c hc n t)
    rw [heq]
    exact lt_of_le_of_lt hcost (by simp)
  | some w =>
    change Integrable (nativeFullRisk w.val n) (μ : Measure (NativePurePolicy n))
    apply Integrable.of_bound (nativeFullRisk_continuous w.val n).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds w.val hlam hz n t).1]
    exact (nativeFullRisk_bounds w.val hlam hz n t).2

theorem envelopeValue_target {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (n : ℕ) (μ : NativePolicy n) (ε : ℝ)
    (hcost : (∫⁻ t, ENNReal.ofReal (fairCost c n t) ∂(μ : Measure (NativePurePolicy n))) ≤ 1)
    (hrisk : ∀ w : World lam δ ζ u K, nativeExpectedRisk w n μ ≤ ε)
    (z : Option ↥S → ℝ) (hzn : priorNonneg z) :
    envelopeValue S c n z ≤ ∑ i, z i * nativeTarget ε i := by
  classical
  let M : Measure (NativePurePolicy n) := μ
  have hInt := nativeConstraint_integrable hlam hz S c hc n μ hcost
  have hIntz : ∀ i : Option ↥S, Integrable (fun t => z i*nativeConstraint (S:=S) c t i) M :=
    fun i => (hInt i).const_mul (z i)
  have hIntsum : Integrable (pureValue S c n z) M := by
    unfold pureValue
    exact integrable_finset_sum _ (fun i _ => hIntz i)
  have hIntbound : ∫ t, pureValue S c n z t ∂M ≤ ∑ i, z i * nativeTarget ε i := by
    unfold pureValue
    rw [integral_finset_sum _ (fun i _ => hIntz i)]
    apply Finset.sum_le_sum
    intro i hi
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hzn i)
    cases i with
    | none =>
      change (∫ t, fairCost c n t ∂M) ≤ 1
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (fairCost_nonneg c hc n))
        (continuous_fairCost c continuous_of_discreteTopology n).aestronglyMeasurable]
      simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ∞) hcost
    | some w => exact hrisk w.val
  have hh : (∫ _, envelopeValue S c n z ∂M) ≤ ∫ t, pureValue S c n z t ∂M :=
    integral_mono (integrable_const _) hIntsum (fun t => envelopeValue_le hlam hz S c hc n z hzn t)
  simpa [M] using hh.trans hIntbound

/-- Reverse direction of the native finite-envelope characterization:
every actual randomized policy induces finite-world envelopes at its own
cap with one common coercive gauge. This is not a restriction on the analyst. -/
theorem native_feasible_to_envelopes (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (hf : nativeFeasible lam δ ζ u K ε n) :
    ∃ c : NativeLabel → ℝ, (∀ q, 0 ≤ c q) ∧ c none=0 ∧
      (∀ q, q ≠ none → 0 < c q) ∧ (∀ R : ℝ, {q | c q ≤ R}.Finite) ∧
      ∀ S : Finset (World lam δ ζ u K), NativeEnvelope S c ε n := by
  obtain ⟨μ,hμ⟩ := hf
  obtain ⟨c,hc,hi,hpos,hco,hcost⟩ := native_coercive_gauge_exists n μ
  refine ⟨c,hc,hi,hpos,hco,?_⟩
  intro S
  refine ⟨envelopeValue S c,?_,?_,?_⟩
  · intro z hz0 e he
    exact envelopeValue_base S c z e he
  · intro k z hk hz0 e he
    exact envelopeValue_step hlam hz S c hc k z hz0 e he
  · intro z hz0
    exact envelopeValue_target hlam hz S c hc n μ ε hcost hμ z hz0

theorem native_envelope_equivalence (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ) :
    nativeFeasible lam δ ζ u K ε n ↔
      ∃ c : NativeLabel → ℝ, (∀ q, 0 ≤ c q) ∧ c none=0 ∧
        (∀ q, q ≠ none → 0 < c q) ∧ (∀ R : ℝ, {q | c q ≤ R}.Finite) ∧
        ∀ S : Finset (World lam δ ζ u K), NativeEnvelope S c ε n := by
  constructor
  · exact native_feasible_to_envelopes lam δ ζ u K hlam hz ε n
  · rintro ⟨c,hc,hi,hpos,hco,hS⟩
    exact native_envelopes_to_uniform lam δ ζ u K hlam hz ε n c hc hi hco hS

#print axioms nativeConstraint_integrable
#print axioms envelopeValue_target
#print axioms native_feasible_to_envelopes
#print axioms native_envelope_equivalence
end
end O35Formal

