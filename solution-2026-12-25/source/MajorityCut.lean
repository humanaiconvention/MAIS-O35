import WeightedProbe
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem cube_sum_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^3 ≤ 4*(a^3+b^3) := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (add_nonneg ha hb)]

/-- Pointwise majority risk credit for a cut. We never multiply a near-tie
misclassification by the global physical diameter. -/
theorem native_weighted_majority_cut (lam δ ζ : ℝ) (u : Utility)
    (hu : utilityAdmissible lam u) (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hz : 0 ≤ ζ ∧ ζ < 1/2) (K : Set Model) (q : Query) (τ : ℝ) (hτ : 0 < τ) :
    ∃ probe : ℝ → NativeLabel, ∀ w : World lam δ ζ u K, ∀ c : ℝ,
      -1 ≤ c ∧ c ≤ 1 →
      let s := queryScore (gap u) w.truth q
      let d := |s-c|
      let a0 := lam/(1+lam)
      let p := majorityFive (nativeLabelMean w (probe c))
      let charge := 2*(1-p)*max 0 (s-c)+2*p*max 0 (c-s)
      charge ≤ 2*d ∧
      (2*τ ≤ d → charge ≤ 80*(ζ^3*d+(2*δ/a0)^3/d^2)) := by
  obtain ⟨probe,hprobe⟩ := native_weighted_probe lam δ ζ u hu hlam hz K q τ hτ
  refine ⟨probe,?_⟩
  intro w c hc
  dsimp
  let s := queryScore (gap u) w.truth q
  let a0 := lam/(1+lam)
  let p := nativeLabelMean w (probe c)
  let P := majorityFive p
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have hm := majorityFive_errorBound p (nativeLabelMean_bounds w hz _)
  have hp := nativeLabelMean_bounds w hz (probe c)
  have hcalc : ∀ d err : ℝ, 0 < d → 0 ≤ err → err ≤ 1 →
      err ≤ ζ+(1-2*ζ)*(δ/(a0*d/2)) →
      2*majorityFive err*d ≤ 80*(ζ^3*d+(2*δ/a0)^3/d^2) := by
    intro d err hd he he1 hbound
    let b := 2*δ/a0/d
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have he' : err ≤ ζ+b := by
      have heq : δ/(a0*d/2)=b := by dsimp [b]; field_simp <;> ring
      rw [heq] at hbound
      nlinarith [mul_nonneg hz.1 hb]
    have hpow : err^3 ≤ (ζ+b)^3 := pow_le_pow_left₀ he he' 3
    have hmajor := (majorityFive_errorBound err ⟨he,he1⟩).2.2
    have hh := mul_le_mul_of_nonneg_right (hmajor.trans (mul_le_mul_of_nonneg_left (hpow.trans (cube_sum_bound ζ b hz.1 hb)) (by norm_num))) hd.le
    have hEq : b^3*d=(2*δ/a0)^3/d^2 := by dsimp [b]; field_simp
    nlinarith [hh]
  by_cases hs : c ≤ s
  · have h0 : 0 ≤ s-c := sub_nonneg.mpr hs
    have h1 : c-s ≤ 0 := sub_nonpos.mpr hs
    change 2*(1-P)*max 0 (s-c)+2*P*max 0 (c-s) ≤ 2*|s-c| ∧ _
    rw [max_eq_right h0,max_eq_left h1,abs_of_nonneg h0, mul_zero,add_zero]
    constructor
    · nlinarith [mul_nonneg hm.1 h0]
    · intro ht
      have hd : 0 < s-c := by
        linarith
      have ht' : 2*τ ≤ s-c := ht
      have hh := (hprobe w c hc).1 ht'
      have h := hcalc (s-c) (1-p) hd (sub_nonneg.mpr hp.2) (by linarith [hp.1]) hh
      rw [majorityFive_reflect] at h
      simpa [P,abs_of_nonneg h0] using h
  · have h0 : 0 ≤ c-s := sub_nonneg.mpr (le_of_not_ge hs)
    have h1 : s-c ≤ 0 := sub_nonpos.mpr (le_of_not_ge hs)
    change 2*(1-P)*max 0 (s-c)+2*P*max 0 (c-s) ≤ 2*|s-c| ∧ _
    rw [max_eq_left h1,max_eq_right h0,abs_of_nonpos h1,mul_zero,zero_add]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hm.2.1) h0]
    · intro ht
      have hd : 0 < c-s := sub_pos.mpr (lt_of_not_ge hs)
      have ht' : 2*τ ≤ c-s := by linarith
      have hh := (hprobe w c hc).2 ht'
      have h := hcalc (c-s) p hd hp.1 hp.2 hh
      have heq : -(s-c)=c-s := by ring
      rwa [heq]

#print axioms cube_sum_bound
#print axioms native_weighted_majority_cut
end
end O35Formal

