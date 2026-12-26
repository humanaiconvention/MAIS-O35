import OuterLower
import VoteCompile
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section
set_option maxHeartbeats 1000000

def testNats (q : ℝ) : ℝ := -Real.log (2*Real.sqrt (q*(1-q)))

theorem testNats_half_log (q : ℝ) (hq : 0 < q ∧ q < 1/2) :
    testNats q=-(1/2:ℝ)*Real.log (4*q*(1-q)) := by
  let A := 2*Real.sqrt (q*(1-q))
  have hA : 0 < A := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hq.1 (by linarith [hq.2])))
  have he : A^2=4*q*(1-q) := by
    dsimp [A]; rw [mul_pow,Real.sq_sqrt (by nlinarith [hq.1,hq.2])]; ring
  have h := Real.log_pow A 2
  rw [he] at h
  change -Real.log A=_
  norm_num at h
  linarith

theorem testNats_bounds (q : ℝ) (hq : 0 < q ∧ q < 1/2) :
    (1-2*q)^2/2 ≤ testNats q ∧
      testNats q ≤ (1-2*q)^2/(2*(4*q*(1-q))) := by
  rw [testNats_half_log q hq]
  let x := 4*q*(1-q)
  have hx : 0 < x := mul_pos (mul_pos (by norm_num) hq.1) (by linarith [hq.2])
  have he : 1-x=(1-2*q)^2 := by dsimp [x]; ring
  have hl := Real.log_le_sub_one_of_pos hx
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hu
  constructor
  · change _  ≤  -(1/2:ℝ)*Real.log x
    linarith
  · change -(1/2:ℝ)*Real.log x ≤ (1-2*q)^2/(2*x)
    rw [←he]
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_right hu hx.le
    field_simp [ne_of_gt hx] at h
    nlinarith

theorem effective_noise_comparison (q t : ℝ) (hq : 0 < q ∧ q < 1/2)
    (ht : 0 ≤ t ∧ t ≤ q/4) :
    let r := q+(1-2*q)*t
    0 < r ∧ r < 1/2 ∧
    9*(1-2*q)^2/32 ≤ testNats r ∧ testNats q ≤ 10*testNats r := by
  let r := q+(1-2*q)*t
  have hqgap : 0 < 1-2*q := by linarith [hq.2]
  have hrgap : 1-2*r=(1-2*q)*(1-2*t) := by dsimp [r]; ring
  have hrg : (3/4)*(1-2*q) ≤ 1-2*r := by
    rw [hrgap]
    have h := mul_le_mul_of_nonneg_left (show (3/4:ℝ) ≤ 1-2*t by linarith [ht.2,hq.2]) hqgap.le
    linarith
  have hqr : q ≤ r := by dsimp [r]; nlinarith [mul_nonneg hqgap.le ht.1]
  have hr : 0 < r ∧ r < 1/2 := ⟨hq.1.trans_le hqr,by nlinarith⟩
  have hL := (testNats_bounds r hr).1
  have hsq : ((3/4)*(1-2*q))^2 ≤ (1-2*r)^2 := pow_le_pow_left₀ (by positivity) hrg 2
  have hL' : 9*(1-2*q)^2/32 ≤ testNats r := by nlinarith
  refine ⟨hr.1,hr.2,hL',?_⟩
  by_cases hsmall : q ≤ 1/16
  · have hx : 0 < 4*q*(1-q) := mul_pos (mul_pos (by norm_num) hq.1) (by linarith [hq.2])
    have hy : 0 < 4*r*(1-r) := mul_pos (mul_pos (by norm_num) hr.1) (by linarith [hr.2])
    have hratio : 4*r*(1-r)/(4*q*(1-q)) ≤ 4/3 := by
      apply (div_le_iff₀ hx).2
      have hrq : r ≤ (5/4)*q := by
        dsimp [r]
        nlinarith [mul_nonneg hq.1.le ht.1,ht.2]
      have h1 := mul_le_mul_of_nonneg_right hrq (show 0 ≤ 1-r by linarith [hr.2])
      have h2 := mul_le_mul_of_nonneg_left (show 1-r ≤ 1 by linarith [hr.1]) (mul_nonneg (by norm_num : (0:ℝ)≤5/4) hq.1.le)
      nlinarith [mul_le_mul_of_nonneg_left (show (15/16:ℝ) ≤ 1-q by linarith) hq.1.le]
    have hlog := Real.log_le_log (div_pos hy hx) hratio
    rw [Real.log_div (ne_of_gt hy) (ne_of_gt hx)] at hlog
    have h43 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)
    have hxsmall : 4*q*(1-q) ≤ 1/4 := by nlinarith [sq_nonneg q]
    have hlogx := Real.log_le_log hx hxsmall
    have h14 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/4)
    rw [testNats_half_log q hq,testNats_half_log r hr]
    linarith
  · have hx : (15/64:ℝ) ≤ 4*q*(1-q) := by
      have h1 : (1/16:ℝ) ≤ q := le_of_not_ge hsmall
      have h2 := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 15/16-q by linarith [hq.2])
      nlinarith
    have hu := (testNats_bounds q hq).2
    have hpos : 0 < 2*(4*q*(1-q)) := by positivity
    have htop : (1-2*q)^2/(2*(4*q*(1-q))) ≤  (32/15)*(1-2*q)^2 := by
      apply (div_le_iff₀ hpos).2
      nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (1-2*q))]
    nlinarith

/-- Elementary comparison with the original Shannon capacity. The exact
leading coefficient is not asserted (it was disproved in the native
counterexample). -/
theorem capNats_gap_comparison (q : ℝ) (hq : 0 ≤ q ∧ q < 1/2) :
    (1-2*q)^2/4 ≤ capNats q ∧ capNats q ≤ (1-2*q)^2 := by
  by_cases h0 : q=0
  · subst q
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [show (1/2:ℝ)=2⁻¹ by norm_num,Real.log_inv] at h2
    simp [capNats]
    constructor <;> linarith
  · have hqp : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm h0)
    have h1q : 0 < 1-q := by linarith [hq.2]
    have he : capNats q=q*Real.log (2*q)+(1-q)*Real.log (2*(1-q)) := by
      unfold capNats
      rw [Real.log_mul (by norm_num) (ne_of_gt hqp),Real.log_mul (by norm_num) (ne_of_gt h1q)]
      ring
    have hu1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < 2*q by positivity)) hq.1
    have hu2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < 2*(1-q) by positivity)) h1q.le
    refine ⟨?_,by rw [he]; nlinarith⟩
    let a := Real.sqrt (2*q)
    let b := Real.sqrt (2*(1-q))
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a^2=2*q := Real.sq_sqrt (by positivity)
    have hb2 : b^2=2*(1-q) := Real.sq_sqrt (by positivity)
    have hl1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
    have hl2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hl1 hl2
    have hla := Real.log_pow a 2
    rw [ha2] at hla
    have hlb := Real.log_pow b 2
    rw [hb2] at hlb
    have hqa : q*a⁻¹=a/2 := by
      apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).2
      field_simp [ne_of_gt ha]
      nlinarith
    have hqb : (1-q)*b⁻¹=b/2 := by
      apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).2
      field_simp [ne_of_gt hb]
      nlinarith
    have hmul1 := mul_le_mul_of_nonneg_left hl1 hq.1
    have hmul2 := mul_le_mul_of_nonneg_left hl2 h1q.le
    rw [mul_sub,hqa] at hmul1
    rw [mul_sub,hqb] at hmul2
    have hc : 2-a-b ≤ capNats q := by rw [he,hla,hlb]; push_cast; nlinarith [hmul1,hmul2]
    have hab : 0 ≤ a*b := mul_nonneg ha.le hb.le
    have hs : (a*b)^2=4*q*(1-q) := by rw [mul_pow,ha2,hb2]; ring
    have hprod : a*b ≤ 1 := by nlinarith [sq_nonneg (1-2*q)]
    have hdiff : (1-2*q)^2 ≤ 2*(1-a*b) := by nlinarith [sq_nonneg (1-a*b)]
    have hsum : (a+b)^2=2+2*a*b := by nlinarith
    have hab2 : a+b ≤ 2 := by nlinarith
    have hlast : 1-a*b ≤ 2*(2-a-b) := by
      have hh := mul_nonneg (sub_nonneg.mpr hab2) (sub_nonneg.mpr hab2)
      nlinarith only [hsum,hh]
    nlinarith

#print axioms testNats_bounds
#print axioms effective_noise_comparison
#print axioms capNats_gap_comparison
end
end O35Formal

