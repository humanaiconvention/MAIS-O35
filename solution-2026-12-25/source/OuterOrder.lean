import OuterMesh
import NoiseRates
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def outerReliabilityTerm (ζ h : ℝ) : ℝ :=
  if ζ=0 then 0 else -Real.log h/testNats ζ

/-- Uniform simplification of the exact certified read budget, in the
original Shannon and testing-capacity orders. This is not an exact
Shannon multiplier. -/
theorem outerReadBound_order (lam δ ζ h : ℝ) (P : ℕ)
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2) (hh : 0 < h ∧ h ≤ 1)
    (hreg : δ ≤ (lam/(1+lam))*h/48) (hP : 0 < P) :
    outerReadBound lam δ ζ h P ≤ 1000000*(Real.log ((P:ℝ)+1)/capNats ζ+outerReliabilityTerm ζ h) := by
  let d := (1-2*ζ)^2
  let L := Real.log ((P:ℝ)+1)
  let V := -Real.log h
  have hdp : 0 < d := by dsimp [d]; exact sq_pos_of_ne_zero (by linarith [hz.2])
  have hd1 : d ≤ 1 := by dsimp [d]; nlinarith [mul_nonneg hz.1 (show 0 ≤ 1-ζ by linarith [hz.2])]
  have hc := capNats_gap_comparison ζ hz
  have hcp : 0 < capNats ζ := by change d/4 ≤ capNats ζ ∧ capNats ζ ≤ d at hc; linarith [hdp,hc.1]
  have hP1 : 1 ≤ (P:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ne_of_gt hP)
  have hL : 1/2 ≤ L := logTwo_lower.trans (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [hP1]))
  have hV : 0 ≤ V := neg_nonneg.mpr (Real.log_nonpos hh.1.le hh.2)
  have hLcap : L ≤ L/capNats ζ := by
    apply (le_div_iff₀ hcp).2
    have h1 : capNats ζ ≤ 1 := hc.2.trans hd1
    nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr h1)]
  have hLd : L/d ≤ L/capNats ζ := div_le_div_of_nonneg_left (by linarith) hcp hc.2
  by_cases hsmall : ζ ≤ h/2
  · unfold outerReadBound
    rw [if_pos hsmall]
    have hRel : 0 ≤ outerReliabilityTerm ζ h := by
      unfold outerReliabilityTerm
      split
      · norm_num
      · rename_i h0
        have hζp : 0 < ζ := lt_of_le_of_ne hz.1 (Ne.symm h0)
        have hct := (testNats_bounds ζ ⟨hζp,hz.2⟩).1
        exact div_nonneg hV (by linarith [hdp])
    change 80*(1+2*L) ≤ 1000000*(L/capNats ζ+outerReliabilityTerm ζ h)
    linarith
  · have hζp : 0 < ζ := by linarith [hh.1]
    let a0 := lam/(1+lam)
    let t := 12*δ*ζ/(a0*h)
    have ha0 : 0 < a0 := by dsimp [a0]; positivity
    have ht : 0 ≤ t ∧ t ≤ ζ/4 := by
      constructor
      · dsimp [t]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ) hz.1) (mul_nonneg ha0.le hh.1.le)
      · dsimp [t]
        apply (div_le_iff₀ (mul_pos ha0 hh.1)).2
        change δ ≤ a0*h/48 at hreg
        have hv := mul_le_mul_of_nonneg_right hreg hz.1
        nlinarith
    let r := outerEffectiveNoise lam δ ζ h
    have hrEq : r=ζ+(1-2*ζ)*t := rfl
    have hr := effective_noise_comparison ζ t ⟨hζp,hz.2⟩ ht
    rw [←hrEq] at hr
    let C := testNats r
    let Cq := testNats ζ
    have hCq : 0 < Cq := by have hh := (testNats_bounds ζ ⟨hζp,hz.2⟩).1; change d/2 ≤ Cq at hh; linarith
    have hC1 := hr.2.2.1
    change 9*d/32 ≤ C at hC1
    have hC : 0<C := by linarith [hdp,hC1]
    have hC2 := hr.2.2.2
    change Cq ≤ 10*C at hC2
    have hf1 : 60/C+1 ≤ 215/d := by
      have h1 : 60/C ≤ 214/d := by
        apply (div_le_div_iff₀ hC hdp).2
        linarith
      have h2 : 1 ≤ 1/d := (le_div_iff₀ hdp).2 (by simpa using hd1)
      linarith [show 214/d+1/d=215/d by ring]
    have hlog : Real.log (2*(P:ℝ)+1) ≤ 2*L := by
      have h := Real.log_le_log (show 0 < 2*(P:ℝ)+1 by positivity)
        (show 2*(P:ℝ)+1 ≤ ((P:ℝ)+1)^2 by nlinarith [sq_nonneg (P:ℝ)])
      rw [Real.log_pow] at h
      norm_num at h
      exact h
    have hf2 : 8*Real.log (2*(P:ℝ)+1)+1 ≤ 18*L := by linarith
    have hfn : 0 ≤ 60/C+1 := by positivity
    have hlogn : 0 ≤ 8*Real.log (2*(P:ℝ)+1)+1 := by
      have h := Real.log_nonneg (show 1 ≤ 2*(P:ℝ)+1 by linarith [hP1])
      linarith
    have hmul := mul_le_mul hf1 hf2 hlogn (by positivity : 0 ≤ 215/d)
    have hreli : 320*V/C ≤ 3200*V/Cq := by
      apply (div_le_div_iff₀ hC hCq).2
      nlinarith [mul_le_mul_of_nonneg_left hC2 hV]
    have hbase : 5*(1+2*L) ≤ 20*(L/capNats ζ) := by linarith
    have hm : 2*(60/C+1)*(8*Real.log (2*(P:ℝ)+1)+1) ≤ 7740*(L/capNats ζ) := by
      have he : (215/d)*(18*L)=3870*(L/d) := by ring
      rw [he] at hmul
      linarith [hLd]
    unfold outerReadBound outerReliabilityTerm
    rw [if_neg hsmall,if_neg (ne_of_gt hζp)]
    change 48*(5*(1+2*L)+2*(60/C+1)*(8*Real.log (2*(P:ℝ)+1)+1)+320*V/C)  ≤ 
      1000000*(L/capNats ζ+V/Cq)
    calc
      _ ≤ 48*(20*(L/capNats ζ)+7740*(L/capNats ζ)+3200*V/Cq) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hbase hm) hreli) (by norm_num)
      _ ≤ _ := by
        have h1 : 0≤L/capNats ζ := div_nonneg (by linarith : 0≤L) hcp.le
        have h2 : 0≤V/Cq := div_nonneg hV hCq.le
        rw [mul_div_assoc]
        linarith only [h1,h2]

#print axioms outerReadBound_order
end
end O35Formal

