import StrongLower
import PackingCompare
import NoiseRates
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section
set_option maxHeartbeats 1000000

/-- Original matching-order expression, with packing spacing 8ε.
The testing term is omitted at zero flip noise. D is any certified
positive physical separation in K; for a nontrivial compact locus one
can choose a constant fraction of its diameter. -/
def nativeOuterRate (lam : ℝ) (K : Set Model) (ζ D ε : ℝ) : ℝ :=
  Real.log ((nativePackingSize lam K (8*ε):ℝ)+1)/capNats ζ +
    if ζ=0 then 0 else Real.log (D/ε)/testNats ζ

theorem nativePackingSize_at_least_two (lam : ℝ) (K : Set Model) (r : ℝ)
    (hlam : 0 ≤ lam) (hr : 0 < r)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : r ≤ nativeModelDistance m0 m1) :
    2 ≤ nativePackingSize lam K r := by
  apply nativePackingSize_max lam K r hlam hr 2
  let m := fun i : Fin 2 => if i=0 then m0 else m1
  refine ⟨m,?_ ,?_⟩
  · intro i
    fin_cases i
    · simpa [m] using hm0
    · simpa [m] using hm1
  · intro i j hne
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · simpa [m] using hsep
    · change r≤nativeModelDistance m1 m0
      rw [nativeModelDistance_symm m1 m0]
      exact hsep
    · exact (hne rfl).elim

/-- The constant 9/16 in the strong packing bound makes the logarithmic
converse useful even when K has only two separated possibilities. -/
theorem strong_packing_log (P n : ℕ) (hP : 2 ≤ P) (d : ℝ) (hd : 0 ≤ d)
    (hpack : (9/16:ℝ)*(P:ℝ) ≤ (1+d)^n) :
    Real.log ((P:ℝ)+1) ≤ 16*(n:ℝ)*d := by
  have hP2 : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hPp : 0 < (P:ℝ) := by linarith
  have ht : (1:ℝ) ≤ (P:ℝ)/2 := by linarith
  have hpow1 : (P:ℝ)/2 ≤ ((P:ℝ)/2)^16 := by
    simpa using pow_le_pow_right₀ ht (by norm_num : (1:ℕ) ≤ 16)
  have hpow2 : (3:ℝ) ≤ (9/8:ℝ)^16 := by norm_num
  have hmul := mul_le_mul hpow2 hpow1 (by positivity : 0 ≤ (P:ℝ)/2) (by positivity : 0 ≤ (9/8:ℝ)^16)
  rw [←mul_pow] at hmul
  have hP1 : (P:ℝ)+1 ≤ ((9/16:ℝ)*(P:ℝ))^16 := by
    have he : (9/8:ℝ)*((P:ℝ)/2)=(9/16:ℝ)*(P:ℝ) := by ring
    rw [he] at hmul
    linarith
  have hl1 := Real.log_le_log (show 0 < (P:ℝ)+1 by positivity) hP1
  have hl2 := Real.log_le_log (show 0 < (9/16:ℝ)*(P:ℝ) by positivity) hpack
  rw [Real.log_pow] at hl1 hl2
  have hl3 := Real.log_le_sub_one_of_pos (show 0 < 1+d by linarith)
  have hh := mul_le_mul_of_nonneg_left hl3 (show 0 ≤ (n:ℝ) by positivity)
  norm_num at hl1
  linarith [hl1,hl2,hh]

/-- Uniform unrestricted adaptive outer lower bound for the original
expected physical loss. No restriction to the constructed observer or
any finite query menu is used. -/
theorem native_outer_rate_lower (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (D ε : ℝ) (hD : 0 < D) (he : 0 < ε ∧ ε ≤ D/16)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : D ≤ nativeModelDistance m0 m1)
    (n : ℕ) (hf : nativeFeasible lam δ ζ u K ε n) :
    nativeOuterRate lam K ζ D ε ≤ 100*(n:ℝ) := by
  let P := nativePackingSize lam K (8*ε)
  let d := (1-2*ζ)^2
  have hdp : 0 < d := sq_pos_of_ne_zero (by linarith [hz.2])
  have hP : 2 ≤ P := nativePackingSize_at_least_two lam K (8*ε) hlam (by linarith [he.1])
    m0 m1 hm0 hm1 (by linarith [he.2,hsep])
  obtain ⟨m,hm,hpack⟩ := nativePackingSize_attained lam K (8*ε)
  have hstrong := native_packing_lower_strong hlam hδ hz P n (by omega) m hm (4*ε) ε
    (by linarith [he.1]) (by ring_nf; exact le_rfl) (by
      intro i j hne
      have h := hpack i j hne
      linarith) hf
  change (9/16:ℝ)*(P:ℝ) ≤ (1+d)^n at hstrong
  have hlog := strong_packing_log P n hP d hdp.le hstrong
  have hc := capNats_gap_comparison ζ hz
  change d/4 ≤ capNats ζ ∧ capNats ζ ≤ d at hc
  have hcp : 0 < capNats ζ := by linarith [hdp,hc.1]
  have hpackTerm : Real.log ((P:ℝ)+1)/capNats ζ ≤ 64*(n:ℝ) := by
    apply (div_le_iff₀ hcp).2
    have hh := mul_le_mul_of_nonneg_left hc.1 (show 0 ≤ 64*(n:ℝ) by positivity)
    nlinarith
  unfold nativeOuterRate
  change Real.log ((P:ℝ)+1)/capNats ζ+(if ζ=0 then 0 else Real.log (D/ε)/testNats ζ)  ≤  _
  by_cases hζ : ζ=0
  · rw [if_pos hζ]; linarith
  · have hζp : 0 < ζ := lt_of_le_of_ne hz.1 (Ne.symm hζ)
    have hct : 0 < testNats ζ := by
      have h := (testNats_bounds ζ ⟨hζp,hz.2⟩).1
      change d/2 ≤ testNats ζ at h
      linarith
    have hrel := native_reliability_lower hlam hδ hz m0 m1 hm0.1 hm1.1 hm0.2 hm1.2 ε n hf
    let A := 4*ζ*(1-ζ)
    have hA : 0 < A := mul_pos (mul_pos (by norm_num) hζp) (by linarith [hz.2])
    have h1 : D*A^n/4 ≤ ε := by
      have hh := mul_le_mul_of_nonneg_right hsep (pow_nonneg hA.le n)
      change nativeModelDistance m0 m1*A^n/4 ≤ ε at hrel
      linarith
    have h2 : A^n ≤ 4*ε/D := by
      apply (le_div_iff₀ hD).2
      linarith
    have hlog := Real.log_le_log (pow_pos hA n) h2
    rw [Real.log_pow,Real.log_div (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<4) he.1)) (ne_of_gt hD),Real.log_mul (by norm_num) (ne_of_gt he.1)] at hlog
    have ht := testNats_half_log ζ ⟨hζp,hz.2⟩
    change testNats ζ=-(1/2:ℝ)*Real.log A at ht
    have hDε : (16:ℝ) ≤ D/ε := (le_div_iff₀ he.1).2 (by linarith [he.2])
    have hlarge := Real.log_le_log (by norm_num : (0:ℝ) < 16) hDε
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow,Real.log_div (ne_of_gt hD) (ne_of_gt he.1)] at hlarge
    have hlog4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    have hrelTerm : Real.log (D/ε)/testNats ζ ≤ 4*(n:ℝ) := by
      apply (div_le_iff₀ hct).2
      rw [Real.log_div (ne_of_gt hD) (ne_of_gt he.1)]
      rw [hlog4] at hlog
      norm_num at hlarge
      nlinarith
    rw [if_neg hζ]
    linarith

#print axioms nativePackingSize_at_least_two
#print axioms strong_packing_log
#print axioms native_outer_rate_lower
end
end O35Formal

