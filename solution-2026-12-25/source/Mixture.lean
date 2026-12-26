import GaugeLimit
import Separation
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace O35Formal
noncomputable section

def finiteLaw {T : Type} [MeasurableSpace T] (S : Finset T) (a : T → ℝ)
    (ha : ∀ t ∈ S, 0 ≤ a t) (hs : ∑ t ∈ S, a t = 1) : ProbabilityMeasure T :=
  ⟨∑ t ∈ S, ENNReal.ofReal (a t) • Measure.dirac t, ⟨by
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg ha, hs, ENNReal.ofReal_one]⟩⟩

theorem finiteLaw_integral {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T]
    (S : Finset T) (a f : T → ℝ) (ha : ∀ t ∈ S, 0 ≤ a t)
    (hs : ∑ t ∈ S, a t = 1) :
    (∫ t, f t ∂(finiteLaw S a ha hs : Measure T)) = ∑ t ∈ S, a t*f t := by
  unfold finiteLaw
  change (∫ t, f t ∂(∑ t ∈ S, ENNReal.ofReal (a t) • Measure.dirac t)) = _
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro t ht
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha t ht), smul_eq_mul]
  · intro t ht
    exact (integrable_dirac (by simp : ‖f t‖ₑ < ∞)).smul_measure (by simp)

theorem finiteLaw_lintegral {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T]
    (S : Finset T) (a f : T → ℝ) (ha : ∀ t ∈ S, 0 ≤ a t)
    (hs : ∑ t ∈ S, a t = 1) (hf : ∀ t ∈ S, 0 ≤ f t) :
    (∫⁻ t, ENNReal.ofReal (f t) ∂(finiteLaw S a ha hs : Measure T)) =
      ENNReal.ofReal (∑ t ∈ S, a t*f t) := by
  unfold finiteLaw
  change (∫⁻ t, ENNReal.ofReal (f t) ∂(∑ t ∈ S, ENNReal.ofReal (a t) • Measure.dirac t)) = _
  rw [lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg
    (fun t ht => mul_nonneg (ha t ht) (hf t ht))]
  apply Finset.sum_congr rfl
  intro t ht
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (ha t ht)]

def nativeConstraint {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    {S : Finset (World lam δ ζ u K)} {n : ℕ}
    (c : NativeLabel → ℝ) (t : NativePurePolicy n) :
    Option ↥S → ℝ
  | none => fairCost c n t
  | some w => nativeFullRisk w.val n t

def nativeTarget {W : Type} (ε : ℝ) : Option W → ℝ
  | none => 1
  | some _ => ε

/-- Arbitrarily accurate finite-prior synthesis with one coercive auxiliary
fair-bit price is sufficient for a single randomized native O35 policy at
the exact requested expected loss, for every legal persistent world. -/
theorem native_finite_prior_to_uniform (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (hco : ∀ R : ℝ, {q | c q ≤ R}.Finite)
    (hBayes : ∀ S : Finset (World lam δ ζ u K), ∀ z : Option ↥S → ℝ,
      (∀ i, 0 ≤ z i) → ∀ e : ℝ, 0 < e →
      ∃ t : NativePurePolicy n,
        (∑ i, z i * nativeConstraint (S:=S) c t i) ≤
          (∑ i, z i * nativeTarget ε i)+e) :
    nativeFeasible lam δ ζ u K ε n := by
  classical
  apply native_uniform_gauge_limit lam δ ζ u K hlam hz ε n c hc hco
  intro S e he
  let d := min e 1
  have hd : 0 < d := lt_min he (by norm_num)
  have hde : d ≤ e := min_le_left _ _
  have hd1 : d ≤ 1 := min_le_right _ _
  obtain ⟨T,a,ha,hs,hr⟩ := finite_prior_separation (nativeConstraint (S:=S) c)
    (nativeTarget ε) (hBayes S) d hd
  refine ⟨finiteLaw T a ha hs,?_,?_⟩
  · rw [finiteLaw_lintegral T a (fairCost c n) ha hs
      (fun t _ => fairCost_nonneg c hc n t)]
    have h := hr none
    simp only [nativeConstraint,nativeTarget] at h
    exact (ENNReal.ofReal_le_ofReal (show ∑ t ∈ T, a t * fairCost c n t ≤ 2 by linarith)).trans_eq (by norm_num)
  · intro w hw
    unfold nativeExpectedRisk
    rw [finiteLaw_integral]
    have h := hr (some ⟨w,hw⟩)
    simp only [nativeConstraint,nativeTarget] at h
    linarith

#print axioms finiteLaw_integral
#print axioms finiteLaw_lintegral
#print axioms native_finite_prior_to_uniform
end
end O35Formal

