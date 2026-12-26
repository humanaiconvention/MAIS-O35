import CoarseSearch
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Explicit coarse repetition, reliability-moment and iteration budgets.
The leading cost is log M times (1+1/C) plus log(1/B)/C, where C is the
single-comparison affinity exponent. This avoids the extra union-bound
logarithm of naive noisy bisection. -/
theorem coarse_budget (A B : ℝ) (hA : 0 < A ∧ A < 1) (hB : 0 < B ∧ B ≤ 1)
    (M : ℕ) (hM : 0 < M) :
    ∃ m l T : ℕ, 5 ≤ l ∧ 2*A^m ≤ (3/16:ℝ)^l ∧
      ((7/8:ℝ)^T*((M:ℝ)-1))^l ≤ B ∧
      (m*(2*T):ℝ) ≤ 2*(60/(-Real.log A)+1)*(8*Real.log ((M:ℝ)+1)+1)+
        320*(-Real.log B)/(-Real.log A) := by
  let C := -Real.log A
  have hC : 0 < C := neg_pos.mpr (Real.log_neg hA.1 hA.2)
  let m := ⌈60/C⌉₊
  have hm1 : 60/C ≤ (m:ℝ) := Nat.le_ceil _
  have hm2 : (m:ℝ) ≤ 60/C+1 := (Nat.ceil_lt_add_one (show 0 ≤ 60/C by positivity)).le
  have hmC : 60 ≤ (m:ℝ)*C := (div_le_iff₀ hC).1 hm1
  let l := ⌊(m:ℝ)*C/10⌋₊
  have hl1 : (l:ℝ) ≤ (m:ℝ)*C/10 := Nat.floor_le (by positivity)
  have hl2 : (m:ℝ)*C/10 < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hl5 : 5 ≤ l := by exact_mod_cast (show (5:ℝ) ≤ (l:ℝ) by linarith)
  have hlp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hlC : (m:ℝ)*C ≤ 20*(l:ℝ) := by linarith
  let U := Real.log ((M:ℝ)+1)
  let V := -Real.log B
  have hU : 0 ≤ U := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  have hV : 0 ≤ V := neg_nonneg.mpr (Real.log_nonpos hB.1.le hB.2)
  let T := ⌈8*(U+V/(l:ℝ))⌉₊
  have hT1 : 8*(U+V/(l:ℝ)) ≤ (T:ℝ) := Nat.le_ceil _
  have hT2 : (T:ℝ) ≤ 8*(U+V/(l:ℝ))+1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨m,l,T,hl5,?_,?_,?_⟩
  · apply (Real.log_le_log_iff (mul_pos (by norm_num) (pow_pos hA.1 _)) (by positivity)).1
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (ne_of_gt hA.1)),Real.log_pow,Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16/3)
    have he : Real.log (3/16:ℝ)= -Real.log (16/3:ℝ) := by
      rw [show (3/16:ℝ)=(16/3:ℝ)⁻¹ by norm_num,Real.log_inv]
    rw [he]
    have hh := mul_le_mul_of_nonneg_left h16 (show 0 ≤ (l:ℝ) by positivity)
    have hlog : Real.log A = -C := by simp [C]
    rw [hlog]
    norm_num at h2 h16 hh
    nlinarith [hmC,hl1,hh,h2]
  · have hM0 : 0 ≤ (M:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hM)))
    have hsmall : ((7/8:ℝ)^T*((M:ℝ)-1))^l  ≤  ((7/8:ℝ)^T*((M:ℝ)+1))^l :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hM0)
        (mul_le_mul_of_nonneg_left (by linarith : (M:ℝ)-1 ≤ (M:ℝ)+1) (by positivity)) _
    refine hsmall.trans ?_
    apply (Real.log_le_log_iff (by positivity) hB.1).1
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have h78 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/8)
    have hh := mul_le_mul_of_nonneg_left h78 (show 0 ≤ (T:ℝ) by positivity)
    norm_num at hh
    have hbase : (T:ℝ)*Real.log (7/8:ℝ)+U ≤ -V/(l:ℝ) := by rw [neg_div]; linarith [hT1,hh]
    have hlogB : Real.log B = -V := by simp [V]
    rw [hlogB]
    change (l:ℝ)*((T:ℝ)*Real.log (7/8:ℝ)+U) ≤ -V
    have hhh := mul_le_mul_of_nonneg_left hbase hlp.le
    have he : (l:ℝ)*(-V/(l:ℝ))=-V := by field_simp
    rwa [he] at hhh
  · have hmT := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ 2*(m:ℝ) by positivity)
    have hmU := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ 2*(8*U+1) by positivity)
    have hml : (m:ℝ)/(l:ℝ) ≤ 20/C := by
      apply (div_le_div_iff₀ hlp hC).2
      simpa [mul_comm] using hlC
    have hmV := mul_le_mul_of_nonneg_right hml (show 0 ≤ 16*V by positivity)
    change (m*(2*T):ℝ) ≤ 2*(60/C+1)*(8*U+1)+320*V/C
    push_cast
    have hh : 2*(m:ℝ)*(8*(U+V/(l:ℝ))+1) =
      (m:ℝ)*(2*(8*U+1))+((m:ℝ)/(l:ℝ))*(16*V) := by ring
    have hh' : (60/C+1)*(2*(8*U+1))+(20/C)*(16*V) =
        2*(60/C+1)*(8*U+1)+320*V/C := by ring
    rw [hh] at hmT
    rw [←hh']
    nlinarith
#print axioms coarse_budget
end
end O35Formal

