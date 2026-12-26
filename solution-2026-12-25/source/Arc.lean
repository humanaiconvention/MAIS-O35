import Reverse
import PathScalar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory
namespace O35Formal
noncomputable section

/-- The integral estimate for a regular interval, allowing a finite or null
set of exceptional times. The ratio control is in the exact truncated log
metric used by the variational acquisition price. -/
theorem native_interval_domination (a b aα av : ℝ) (hab : a ≤ b)
    (hα : 0 ≤ aα) (hv : 0 ≤ av) (hbudget : b-a+aα+av ≤ 1/2)
    (v : ℝ → ℝ) (s : ℝ) (hvs : 0 ≤ v s)
    (hInt : IntervalIntegrable v volume a b)
    (hcontrol : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 ≤ v t ∧ logDist (v t) (v s) ≤ av) :
    (∫ t in a..b, v t) ≤ ((1-aα)/2)*v s := by
  have hav1 : av < 1 := by linarith
  have hbound : ∀ᵐ t ∂(volume.restrict (Icc a b)), v t ≤ Real.exp av * v s := by
    filter_upwards [hcontrol] with t ht
    exact small_logDist_controls_ratio (v t) (v s) av ht.1 hvs hav1 ht.2
  calc
    (∫ t in a..b, v t) ≤ ∫ _ in a..b, Real.exp av * v s := by
      apply intervalIntegral.integral_mono_ae_restrict hab hInt intervalIntegrable_const
      exact hbound
    _ = (b-a)*(Real.exp av*v s) := by simp [smul_eq_mul]; ring
    _ ≤ ((1-aα)/2)*v s := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (segment_budget (b-a) aα av (sub_nonneg.mpr hab) hα hv hbudget) hvs

/-- One-read compilation for the full native likelihood split over a single
short arc. The hypotheses on selected regular times only require closeness
of endpoints; the selected times and query may depend on the actual prior. -/
theorem native_arc_compiler {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ)
    (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (H0 H1 : (Option ↥S → ℝ) → ℝ)
    (H v : ℝ → (Option ↥S → ℝ) → ℝ) (α : ℝ → ℝ) (regular : Set ℝ)
    (aα : ℝ) (hα : 0 ≤ aα)
    (hαrange : ∀ t ∈ regular, 0 ≤ α t ∧ α t ≤ 1)
    (hosc : ∀ s ∈ regular, ∀ t ∈ regular, α t ≤ α s+aα)
    (hv : ∀ t ∈ regular, ∀ z, priorNonneg z → 0 ≤ v t z)
    (hdom : ∀ t ∈ regular, ∀ z, priorNonneg z → H0 z-H1 z ≤ ((1-aα)/2)*v t z)
    (hloc : ∀ t ∈ regular, ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
      ∃ q : NativeLabel,
        α t*v t z-e ≤ defic (H t) z
          (splitPrior (auxMean S) z q false) (splitPrior (auxMean S) z q true)
          (priceAt (auxPrice c) z q) -
          (1-α t)*(v t (splitPrior (auxMean S) z q false)+v t (splitPrior (auxMean S) z q true)))
    (hclose0 : ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
      ∃ t ∈ regular, ∀ q : NativeLabel,
        |H t z-H0 z| ≤ e ∧
        |H t (splitPrior (auxMean S) z q false)-H0 (splitPrior (auxMean S) z q false)| ≤ e ∧
        |H t (splitPrior (auxMean S) z q true)-H0 (splitPrior (auxMean S) z q true)| ≤ e)
    (hclose1 : ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
      ∃ t ∈ regular, ∀ q : NativeLabel,
        |H t z-H1 z| ≤ e ∧
        |H t (splitPrior (auxMean S) z q false)-H1 (splitPrior (auxMean S) z q false)| ≤ e ∧
        |H t (splitPrior (auxMean S) z q true)-H1 (splitPrior (auxMean S) z q true)| ≤ e) :
    ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
      ∃ q : NativeLabel, priceAt (auxPrice c) z q+
        H0 (splitPrior (auxMean S) z q false)+H0 (splitPrior (auxMean S) z q true) ≤ H1 z+e := by
  intro z hzn e he
  have hsmall : 0 < e/4 := by positivity
  obtain ⟨s,hs,hcs⟩ := hclose0 z hzn (e/4) hsmall
  by_cases h : (1-aα)/2 ≤ α s
  · obtain ⟨q,hq⟩ := hloc s hs z hzn (e/4) hsmall
    refine ⟨q,?_⟩
    have h0 := splitPrior_nonneg (auxMean S) (auxMean_bounds hz S) z hzn q false
    have h1 := splitPrior_nonneg (auxMean S) (auxMean_bounds hz S) z hzn q true
    have hD := (hdom s hs z hzn).trans (mul_le_mul_of_nonneg_right h (hv s hs z hzn))
    obtain ⟨hz0,hz1,hz2⟩ := hcs q
    have hh : α s*v s z-e ≤ defic H0 z
        (splitPrior (auxMean S) z q false) (splitPrior (auxMean S) z q true)
        (priceAt (auxPrice c) z q) -
        (1-α s)*(v s (splitPrior (auxMean S) z q false)+v s (splitPrior (auxMean S) z q true)) := by
      unfold defic at *
      linarith [(abs_le.mp hz0).2,(abs_le.mp hz1).1,(abs_le.mp hz2).1]
    exact compile_left_endpoint H0 H1 (v s) _ _ _ _ _ _ (hαrange s hs).2
      (add_nonneg (hv s hs _ h0) (hv s hs _ h1)) hh hD
  · obtain ⟨t,ht,hct⟩ := hclose1 z hzn (e/4) hsmall
    have ha : (1-aα)/2 ≤ 1-α t := by linarith [hosc s hs t ht]
    obtain ⟨q,hq⟩ := hloc t ht z hzn (e/4) hsmall
    refine ⟨q,?_⟩
    have h0 := splitPrior_nonneg (auxMean S) (auxMean_bounds hz S) z hzn q false
    have h1 := splitPrior_nonneg (auxMean S) (auxMean_bounds hz S) z hzn q true
    have hD0 := (hdom t ht _ h0).trans (mul_le_mul_of_nonneg_right ha (hv t ht _ h0))
    have hD1 := (hdom t ht _ h1).trans (mul_le_mul_of_nonneg_right ha (hv t ht _ h1))
    obtain ⟨hz0,hz1,hz2⟩ := hct q
    have hh : α t*v t z-e ≤ defic H1 z
        (splitPrior (auxMean S) z q false) (splitPrior (auxMean S) z q true)
        (priceAt (auxPrice c) z q) -
        (1-α t)*(v t (splitPrior (auxMean S) z q false)+v t (splitPrior (auxMean S) z q true)) := by
      unfold defic at *
      linarith [(abs_le.mp hz0).2,(abs_le.mp hz1).1,(abs_le.mp hz2).1]
    exact compile_right_endpoint H0 H1 (v t) _ _ _ _ _ _ (hαrange t ht).1 (hv t ht z hzn) hh hD0 hD1

#print axioms native_interval_domination
#print axioms native_arc_compiler
end
end O35Formal
