import OuterOrder
import RateLower
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section
set_option maxHeartbeats 1000000

def outerScale (L δ0 : ℝ) : ℝ := 22000*(max (L/4) (1/(4*δ0))+1)

def outerMatchingConstant (L δ0 D : ℝ) : ℝ :=
    let A := outerScale L δ0
    let Q : ℕ := (⌈64*A⌉₊+1)^3
    1000000*(1+2*Real.log ((Q:ℝ)+1)+Real.log (A/D))

theorem nativePure_feasible {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (ε : ℝ) (n : ℕ) (t : NativePurePolicy n)
    (ht : ∀ w : World lam δ ζ u K,nativeFullRisk w n t ≤ ε) :
    nativeFeasible lam δ ζ u K ε n := by
  let μ : NativePolicy n := ⟨Measure.dirac t,⟨by simp⟩⟩
  refine ⟨μ,?_⟩
  intro w
  change (∫ x,nativeFullRisk w n x ∂Measure.dirac t) ≤ ε
  rw [integral_dirac]
  exact ht w

/-- Explicit matching-order native outer recovery upper, with the original
compact-locus and utility hypotheses only. The scale bound on regret is
the usual outer-regime condition. The policy is one observer uniform over
all native complete legal tables. -/
theorem native_outer_rate_upper (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (L δ0 D ε : ℝ) (hlam : 0 < lam) (hu : utilityAdmissible lam u)
    (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2) (hL : 0 ≤ L) (hδ0 : 0 < δ0)
    (hO34 : O34Local lam u K L δ0)
    (hD : 0 < D) (he : 0 < ε ∧ ε ≤ D/16)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : D ≤ nativeModelDistance m0 m1)
    (hreg : δ ≤ (lam/(1+lam))*(ε/outerScale L δ0)/48) :
    ∃ n : ℕ,nativeFeasible lam δ ζ u K ε n ∧
      (n:ℝ) ≤ outerMatchingConstant L δ0 D*nativeOuterRate lam K ζ D ε := by
  let A := outerScale L δ0
  let C := max (L/4) (1/(4*δ0))
  have hC : 0 ≤ C := le_trans (by positivity : 0 ≤ L/4) (le_max_left _ _)
  have hA : 1 ≤ A := by
    change 1 ≤ 22000*(C+1)
    linarith
  have hAp : 0 < A := by linarith
  have hD1 : D ≤ 1 := hsep.trans (nativeModelDistance_bounds hlam.le m0 m1 hm0.2 hm1.2).2
  let h := ε/A
  have hh : 0 < h ∧ h ≤ 1 := ⟨div_pos he.1 hAp,(div_le_iff₀ hAp).2 (by linarith [he.2,hD1,hA])⟩
  let e : Fin 16 ≃ (Fin 4 × Fin 4) := (finProdFinEquiv (m := 4) (n := 4)).symm
  obtain ⟨n,hN,t,ht⟩ := native_outer_mesh_recovery lam δ ζ u K L δ0 h hlam hu hδ hz hL hδ0 hO34
    ⟨m0,hm0.1,hm0.2⟩ hh hreg e
  have hε : 22000*(C+1)*h=ε := by
    change A*h=ε
    dsimp [h]
    field_simp [ne_of_gt hAp]
  have hf : nativeFeasible lam δ ζ u K ε n := nativePure_feasible ε n t (fun w => by
    have hw := ht w
    rw [hε] at hw
    exact hw)
  refine ⟨n,hf,?_⟩
  let P := nativePackingSize lam K (h/4)
  let P' := nativePackingSize lam K (8*ε)
  let Q : ℕ := (⌈64*A⌉₊+1)^3
  have hP : 0 < P := nativePackingSize_pos lam K (h/4) hlam.le (by linarith [hh.1]) ⟨m0,hm0⟩
  have hP' : 0 < P' := nativePackingSize_pos lam K (8*ε) hlam.le (by linarith [he.1]) ⟨m0,hm0⟩
  have hcompare := nativePacking_compare lam K (h/4) (8*ε) hlam.le (by linarith [hh.1])
    ⟨by linarith [he.1],by linarith [he.2,hD1]⟩
  have hq : 2*(8*ε)/(h/4)=64*A := by dsimp [h]; field_simp [ne_of_gt he.1,ne_of_gt hAp] <;> ring
  rw [hq] at hcompare
  change P ≤ P'*Q at hcompare
  have hlogP : Real.log ((P:ℝ)+1) ≤ 
      (1+2*Real.log ((Q:ℝ)+1))*Real.log ((P':ℝ)+1) := by
    have hcast : (P:ℝ) ≤ (P':ℝ)*(Q:ℝ) := by exact_mod_cast hcompare
    have hprod : (P:ℝ)+1 ≤ ((P':ℝ)+1)*((Q:ℝ)+1) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) P',Nat.cast_nonneg (α:=ℝ) Q]
    have hlog := Real.log_le_log (show 0 < (P:ℝ)+1 by positivity) hprod
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    have hP1 : (1:ℝ) ≤ P' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ne_of_gt hP')
    have hL : 1/2 ≤ Real.log ((P':ℝ)+1) := logTwo_lower.trans (Real.log_le_log (by norm_num) (by linarith))
    have hQ : 0 ≤ Real.log ((Q:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) Q])
    nlinarith [mul_nonneg hQ (show 0 ≤ 2*Real.log ((P':ℝ)+1)-1 by linarith)]
  have hc := capNats_gap_comparison ζ hz
  have hcap : 0 < capNats ζ := by
    have hp : 0 < (1-2*ζ)^2 := sq_pos_of_ne_zero (by linarith [hz.2])
    linarith [hc.1]
  let J := 1+2*Real.log ((Q:ℝ)+1)+Real.log (A/D)
  have hQ : 0 ≤ Real.log ((Q:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) Q])
  have hAD : 0 ≤ Real.log (A/D) := Real.log_nonneg ((le_div_iff₀ hD).2 (by linarith [hA,hD1]))
  have hJ : 0 ≤ J := by dsimp [J]; linarith
  have hlogPack : Real.log ((P:ℝ)+1)/capNats ζ ≤ J*(Real.log ((P':ℝ)+1)/capNats ζ) := by
    have hlog := div_le_div_of_nonneg_right hlogP hcap.le
    have he : ((1+2*Real.log ((Q:ℝ)+1))*Real.log ((P':ℝ)+1))/capNats ζ =
        (1+2*Real.log ((Q:ℝ)+1))*(Real.log ((P':ℝ)+1)/capNats ζ) := by ring
    rw [he] at hlog
    have hpos : 0 ≤ Real.log ((P':ℝ)+1)/capNats ζ := div_nonneg
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) P'])) hcap.le
    exact hlog.trans (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) hpos)
  have hlogRel : outerReliabilityTerm ζ h ≤ J*(if ζ=0 then 0 else Real.log (D/ε)/testNats ζ) := by
    by_cases hζ : ζ=0
    · simp [outerReliabilityTerm,hζ]
    · have hζp : 0 < ζ := lt_of_le_of_ne hz.1 (Ne.symm hζ)
      have hct : 0 < testNats ζ := by
        have h1 := (testNats_bounds ζ ⟨hζp,hz.2⟩).1
        have h2 : 0 < (1-2*ζ)^2 := sq_pos_of_ne_zero (by linarith [hz.2])
        linarith
      have hE : -Real.log h=Real.log (D/ε)+Real.log (A/D) := by
        dsimp [h]
        rw [Real.log_div (ne_of_gt he.1) (ne_of_gt hAp),Real.log_div (ne_of_gt hD) (ne_of_gt he.1),
          Real.log_div (ne_of_gt hAp) (ne_of_gt hD)]
        ring
      have hDε : (16:ℝ) ≤ D/ε := (le_div_iff₀ he.1).2 (by linarith [he.2])
      have hL := Real.log_le_log (by norm_num : (0:ℝ) < 16) hDε
      rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow] at hL
      have hL' : 1 ≤ Real.log (D/ε) := by norm_num at hL; linarith [logTwo_lower]
      have hlog : -Real.log h ≤ J*Real.log (D/ε) := by
        rw [hE]
        dsimp [J]
        nlinarith [mul_nonneg hAD (show 0 ≤ Real.log (D/ε)-1 by linarith),mul_nonneg hQ (show 0 ≤ Real.log (D/ε) by linarith)]
      unfold outerReliabilityTerm
      rw [if_neg hζ,if_neg hζ]
      have hh' := div_le_div_of_nonneg_right hlog hct.le
      simpa only [mul_div_assoc] using hh'
  have horder := outerReadBound_order lam δ ζ h P hlam hδ hz hh hreg hP
  change (n:ℝ) ≤ outerReadBound lam δ ζ h P at hN
  calc
    _  ≤  _ := hN.trans horder
    _  ≤  1000000*(J*(Real.log ((P':ℝ)+1)/capNats ζ)+J*(if ζ=0 then 0 else Real.log (D/ε)/testNats ζ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hlogPack hlogRel) (by norm_num)
    _ = _ := by
      change _=1000000*J*(Real.log ((P':ℝ)+1)/capNats ζ+(if ζ=0 then 0 else Real.log (D/ε)/testNats ζ))
      ring

#print axioms nativePure_feasible
#print axioms native_outer_rate_upper
end
end O35Formal

