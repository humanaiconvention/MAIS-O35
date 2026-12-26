import SequenceCompact
import SequencePure
import SequenceSound
import Mathlib.Analysis.Convex.Integral
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem native_sequence_convex {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) (n : ℕ) :
    Convex ℝ (nativeSequenceSet S G n) := by
  intro x hx y hy α β hα hβ hab
  exact native_sequence_mix S G α β hα hβ hab n x.1 y.1 x.2 y.2 hx hy

theorem native_sequence_complete {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K))
    (hlam : 0≤lam) (hz : 0≤ζ ∧ ζ<1/2) (n : ℕ) (ε : ℝ)
    (hf : gridFeasible S G ε n) :
    ∃ r : ↥G → ℝ,(∀ i,r i≤ε) ∧ nativeSequenceFeas S G n 1 r := by
  obtain ⟨μ,hwithin,hμ⟩ := hf
  let M : Measure (NativePurePolicy n) := μ
  let E := ℝ × (↥G → ℝ)
  let f : NativePurePolicy n → E := fun t => (1,fun i => nativeFullRisk i.val n t)
  have hfc : Continuous f := continuous_const.prodMk (continuous_pi (fun i => nativeFullRisk_continuous i.val n))
  have hI : Integrable f M := by
    apply Integrable.of_bound hfc.aestronglyMeasurable 1
    filter_upwards with t
    change ‖((1:ℝ),fun i : ↥G => nativeFullRisk i.val n t)‖≤1
    rw [Prod.norm_def,max_le_iff]
    refine ⟨by norm_num,(pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).2 ?_⟩
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds i.val hlam hz n t).1]
    exact (nativeFullRisk_bounds i.val hlam hz n t).2
  have hAE : ∀ᵐ t ∂M, f t ∈ nativeSequenceSet S G n :=
    hwithin.mono (fun t ht => native_sequence_pure S G hlam hz n t ht)
  have hInt := (native_sequence_convex S G n).integral_mem (native_sequence_compact S G n).isClosed hAE hI
  let L : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (↥G → ℝ)
  have hmass : (∫ t,f t ∂M).1=1 := by
    have hL := L.integral_comp_comm hI
    change (∫ _ : NativePurePolicy n,(1:ℝ) ∂M)=(∫ t,f t ∂M).1 at hL
    simpa [M] using hL.symm
  have hrisk (i : ↥G) : (∫ t,f t ∂M).2 i=nativeExpectedRisk i.val n μ := by
    let Li : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R:=ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (↥G → ℝ))
    have hLi := Li.integral_comp_comm hI
    exact hLi.symm
  let r : ↥G → ℝ := fun i => nativeExpectedRisk i.val n μ
  have heq : (∫ t,f t ∂M)=(1,r) := by
    apply Prod.ext
    · exact hmass
    · funext i; exact hrisk i
  rw [heq] at hInt
  exact ⟨r,fun i => hμ i.val i.property,hInt⟩

/-- The recursive sequence form is an exact finite linear program for
the original finite-menu, finite-world O35 risk, with continuous
physical reports. This includes all private adaptive tree laws. -/
theorem native_sequence_exact {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) (hS : S.Nonempty)
    (hlam : 0≤lam) (hz : 0≤ζ ∧ ζ<1/2) (n : ℕ) (ε : ℝ) :
    gridFeasible S G ε n ↔ ∃ r : ↥G → ℝ,(∀ i,r i≤ε) ∧ nativeSequenceFeas S G n 1 r := by
  constructor
  · exact native_sequence_complete S G hlam hz n ε
  · rintro ⟨r,hr,h⟩
    exact native_sequence_sound S G hS hlam hz n ε r hr h

#print axioms native_sequence_convex
#print axioms native_sequence_complete
#print axioms native_sequence_exact
end
end O35Formal

