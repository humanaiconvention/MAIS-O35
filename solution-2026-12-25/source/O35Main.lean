import RateUpper
import GridLP
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def nativeAdmissiblePart (lam : ℝ) (K : Set Model) : Set Model :=
  {m | m∈K ∧ admissible lam m}

theorem native_zero_read_transfer {lam δ δ' ζ ζ' : ℝ} {u : Utility} {K K' : Set Model}
    (hδ : 0 ≤ δ) (hsubset : nativeAdmissiblePart lam K'⊆nativeAdmissiblePart lam K)
    (ε : ℝ) (hf : nativeFeasible lam δ ζ u K ε 0) :
    nativeFeasible lam δ' ζ' u K' ε 0 := by
  obtain ⟨μ,hμ⟩ := hf
  refine ⟨μ,?_⟩
  intro w
  have hm : w.truth∈nativeAdmissiblePart lam K := hsubset ⟨w.in_locus,w.margin⟩
  let w' : World lam δ ζ u K := optimalWorld (ζ:=ζ) (u:=u) hδ w.truth hm.1 hm.2
  exact hμ w'

theorem all_admissible_fiber (lam : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hu : utilityAdmissible lam u) :
    nativeFiber lam 1 u K (fun _ => 1/2)=nativeAdmissiblePart lam K := by
  ext m
  constructor
  · intro hm; exact ⟨hm.1,hm.2.1⟩
  · intro hm
    refine ⟨hm.1,hm.2,fun q => ⟨by norm_num,by norm_num,?_⟩⟩
    have h := abs_le.mp (queryScore_bound (gap u) m q
      (admissible_truth lam m hlam hm.2) (utility_gap_bounds lam u hu))
    unfold regret
    by_cases hs : 0 ≤ queryScore (gap u) m q
    · rw [max_eq_left hs,max_eq_right (neg_nonpos.mpr hs)]
      nlinarith [h.2]
    · have hs' : queryScore (gap u) m q ≤ 0 := le_of_not_ge hs
      rw [max_eq_right hs',max_eq_left (neg_nonneg.mpr hs')]
      nlinarith [h.1]

/-- Exact no-read case, separate from the positive-cap variational price. -/
theorem native_zero_read_iff (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hu : utilityAdmissible lam u) (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (ε : ℝ) (he : 0 ≤ ε) :
    nativeFeasible lam δ ζ u K ε 0 ↔ physicalRadius (nativeAdmissiblePart lam K) ≤ ε := by
  have hF := all_admissible_fiber lam u K hlam hu
  constructor
  · intro hf
    have h := native_zero_read_transfer (δ' := (1:ℝ)) (ζ' := ζ) (K' := K) hδ (Subset.rfl) ε hf
    have h' := native_fiber_radius_lower hlam hz ε he 0 h (fun _ => (1/2:ℝ))
    rwa [hF] at h'
  · intro he'
    have hf := native_fiber_radius_upper lam 1 ζ u K hlam (fun _ => (1/2:ℝ))
    rw [hF] at hf
    have hsub : nativeAdmissiblePart lam K⊆nativeAdmissiblePart lam (nativeAdmissiblePart lam K) := by
      intro m hm
      exact ⟨hm,hm.2⟩
    obtain ⟨μ,hμ⟩ := native_zero_read_transfer (δ' := δ) (ζ' := ζ) (K' := K)
      (by norm_num : (0:ℝ) ≤ 1) hsub (physicalRadius (nativeAdmissiblePart lam K)) hf
    exact ⟨μ,fun w => (hμ w).trans he'⟩

theorem native_degenerate_locus_zero (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (m : Model) (hm : m∈K ∧ admissible lam m)
    (hdeg : ∀ m'∈K,admissible lam m' → nativeModelDistance m' m=0) :
    nativeFeasible lam δ ζ u K 0 0 := by
  apply nativePure_feasible 0 0 (modelCoord m (admissible_truth lam m hlam hm.2))
  intro w
  change nativeReportLoss w.truth (modelCoord m (admissible_truth lam m hlam hm.2)) ≤ 0
  rw [modelCoord_loss_eq_dist,hdeg w.truth w.in_locus w.margin]

/-- One theorem joins the exact original floor, exact-target matching
variational acquisition for every regret/noise, exact no-read decision,
zero/positive regret outer matching-order native sampled-action bounds.
For the outer section, D is any positive certified pair separation; an
arbitrary nontrivial compact locus has such a witness. -/
theorem native_O35_main (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (L δ0 : ℝ) (hlam : 0 < lam) (hu : utilityAdmissible lam u)
    (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2) (hL : 0 ≤ L) (hδ0 : 0 < δ0)
    (hO34 : O34Local lam u K L δ0)
    (hK : IsCompact {x : NativeReportSpace | coordModel x∈K ∧ admissible lam (coordModel x)}) :
    (nativeAmbiguityFloor lam 0 u K=0) ∧
    (0 < δ ∧ δ ≤ δ0 → L*δ < 1 → nativeAmbiguityFloor lam δ u K ≤ L*δ/2) ∧
    (∀ ε≥0,
      (nativeFeasible lam δ ζ u K ε 0 ↔ physicalRadius (nativeAdmissiblePart lam K) ≤ ε) ∧
      (nativeAmbiguityFloor lam δ u K < ε → ∃ n,nativeFeasible lam δ ζ u K ε n) ∧
      (ε < nativeAmbiguityFloor lam δ u K → ¬∃ n,nativeFeasible lam δ ζ u K ε n) ∧
      ((∃ n,nativeFeasible lam δ ζ u K ε n) ↔ ∃ L',NativePriceBound lam δ ζ u K ε L') ∧
      ((∃ L',NativePriceBound lam δ ζ u K ε L') →
        (∀ n,nativeFeasible lam δ ζ u K ε n → nativeAcquisitionPrice lam δ ζ u K ε ≤ 4*n) ∧
        nativeFeasible lam δ ζ u K ε (⌈2*nativeAcquisitionPrice lam δ ζ u K ε⌉₊+1))) ∧
    (∀ D ε : ℝ,0 < D → 0 < ε ∧ ε ≤ D/16 →
      ∀ m0 m1 : Model,(m0∈K ∧ admissible lam m0) → (m1∈K ∧ admissible lam m1) →
      D ≤ nativeModelDistance m0 m1 →
      δ ≤ (lam/(1+lam))*(ε/outerScale L δ0)/48 →
      (∃ n : ℕ,nativeFeasible lam δ ζ u K ε n ∧ (n:ℝ) ≤ 
        outerMatchingConstant L δ0 D*nativeOuterRate lam K ζ D ε) ∧
      (∀ n : ℕ,nativeFeasible lam δ ζ u K ε n → nativeOuterRate lam K ζ D ε ≤ 100*(n:ℝ))) := by
  refine ⟨O34_zero_floor lam u K hlam.le L δ0 hL hδ0 hO34,?_,?_,?_⟩
  · intro hδsmall hsmall
    exact O34_positive_floor_bound lam δ u K L δ0 hL hδsmall hsmall hO34
  · intro ε he
    refine ⟨native_zero_read_iff lam δ ζ u K hlam.le hu hδ hz ε he,
      fun h => native_above_floor_feasible hlam.le hz hK ε h,?_,
      native_finite_price_iff lam δ ζ u K hlam.le hz ε,
      fun h => native_matching_acquisition lam δ ζ u K hlam.le hz ε h⟩
    rintro h ⟨n,hn⟩
    exact (not_lt_of_ge (native_ambiguity_floor_lower hlam.le hz ε he n hn)) h
  · intro D ε hD he m0 m1 hm0 hm1 hsep hreg
    exact ⟨native_outer_rate_upper lam δ ζ u K L δ0 D ε hlam hu hδ hz hL hδ0 hO34 hD he m0 m1 hm0 hm1 hsep hreg,
      fun n hf => native_outer_rate_lower lam δ ζ u K hlam.le hδ hz D ε hD he m0 m1 hm0 hm1 hsep n hf⟩

#print axioms native_zero_read_iff
#print axioms native_degenerate_locus_zero
#print axioms native_O35_main
end
end O35Formal

