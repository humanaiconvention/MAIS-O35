import NativeCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace O35Formal
noncomputable section

/-- Truncation is essential for the acquisition length. A distance below one
cannot hide a large logarithmic jump or a change of zero support. -/
def logDist (a b : ℝ) : ℝ :=
  if a=0 then (if b=0 then 0 else 1)
  else if b=0 then 1 else min 1 |Real.log a-Real.log b|

theorem small_logDist_controls_ratio (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : d < 1) (h : logDist a b ≤ d) : a ≤ Real.exp d*b := by
  by_cases ha0 : a=0
  · rw [ha0]
    exact mul_nonneg (Real.exp_pos d).le hb
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hb0 : b=0
    · simp [logDist,ha0,hb0] at h
      linarith
    · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      simp only [logDist,ha0,hb0,if_false] at h
      have hab : |Real.log a-Real.log b| ≤ d := by
        rcases le_total 1 |Real.log a-Real.log b| with h1|h1
        · rw [min_eq_left h1] at h; linarith
        · rwa [min_eq_right h1] at h
      have hlog : Real.log a ≤ d+Real.log b := by linarith [(abs_le.mp hab).2]
      calc
        a = Real.exp (Real.log a) := (Real.exp_log hap).symm
        _ ≤ Real.exp (d+Real.log b) := Real.exp_le_exp.mpr hlog
        _ = Real.exp d*b := by rw [Real.exp_add,Real.exp_log hbp]

/-- The numerical budget in the local one-read compilation.  It permits
small jumps across piecewise-C1 boundaries: only the interior total variation,
not the nominal number of breakpoints, matters. -/
theorem segment_budget (h a b : ℝ) (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbudget : h+a+b ≤ 1/2) : h*Real.exp b ≤ (1-a)/2 := by
  have hb1 : 0 < 1-b := by linarith
  have he : 1-b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
  rw [Real.exp_neg] at he
  have hexp : (1-b)*Real.exp b ≤ 1 := by
    apply (le_div_iff₀ (Real.exp_pos b)).1
    simpa only [one_div] using he
  have hh' : h ≤ ((1-a)/2)*(1-b) := by
    have hab := mul_nonneg ha hb
    nlinarith
  have hA : 0 ≤ (1-a)/2 := by linarith
  calc
    h*Real.exp b ≤ (((1-a)/2)*(1-b))*Real.exp b :=
      mul_le_mul_of_nonneg_right hh' (Real.exp_pos b).le
    _ = ((1-a)/2)*((1-b)*Real.exp b) := by ring
    _ ≤ ((1-a)/2)*1 := mul_le_mul_of_nonneg_left hexp hA
    _ = (1-a)/2 := mul_one _

#print axioms small_logDist_controls_ratio
#print axioms segment_budget
end
end O35Formal

