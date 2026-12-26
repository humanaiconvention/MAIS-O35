import FineScore
import FullFromScore
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- A bounded score range with small flip noise needs no coarse localization: all separated public occupied
centers are searched directly using the signed-distance regret bound. -/
theorem native_direct_outer_from_cover (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (L δ0 τ h : ℝ) (hlam : 0 < lam) (hu : utilityAdmissible lam u)
    (hδ : 0 ≤ δ) (hz : 0≤ζ ∧ ζ<1/2) (hL : 0 ≤ L) (hδ0 : 0 < δ0) (hτ : 0 < τ) (hh : 0 < h)
    (hO34 : O34Local lam u K L δ0) (hn : ∃ model∈K,admissible lam model)
    (e : Fin 16 ≃ (Fin 4 × Fin 4)) (n a : ℕ) (hi : Fin 16 → ℕ) (c : Fin 16 → ℕ → ℝ)
    (hhi : ∀ j,hi j ≤ 2^n) (hc : ∀ j,Monotone (c j))
    (hcube : ∀ j k,k < hi j → -1 ≤ c j k ∧ c j k ≤ 1)
    (hspace : ∀ j i k,i < hi j-1 → k < hi j-1 → i≠k →
      h ≤ |(c j i+c j (i+1))/2-(c j k+c j (k+1))/2|)
    (hcover : ∀ model∈K,admissible lam model → ∀ j,∃ i < hi j,
      |score (gap u) model (e j).1 (e j).2-c j i| ≤ h)
    (hrange : ∀ model∈K,admissible lam model → ∀ j i,i < hi j →
      |score (gap u) model (e j).1 (e j).2-c j i| ≤ h*(a:ℝ)) :
    ∃ t : NativePurePolicy ((5*n)*16),∀ w : World lam δ ζ u K,
      nativeFullRisk w ((5*n)*16) t ≤ max (L/4) (1/(4*δ0))*
        (32*(5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/(lam/(1+lam)))^3/h^2)+τ) := by
  let R := 5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/(lam/(1+lam)))^3/h^2
  have htrees : ∀ j : Fin 16,∃ t : FullTree NativeLabel ℝ (5*n),
      ∀ w : World lam δ ζ u K, fullRisk (nativeLabelMean w)
        (fun y => |score (gap u) w.truth (e j).1 (e j).2-y|) (5*n) t ≤ R := by
    intro j
    obtain ⟨t,ht⟩ := native_fine_score_policy lam δ ζ u hu hlam hδ hz K (pureQuery (e j).1 (e j).2)
      h hh n (hi j) a (hhi j) (c j) (hc j) (hcube j) (fun i hi' k hk hne => hspace j i k hi' hk hne)
    refine ⟨t,?_⟩
    intro w
    have hcov := hcover w.truth w.in_locus w.margin j
    have hra := hrange w.truth w.in_locus w.margin j
    have hw := ht w (by simpa only [queryScore_pure] using hcov) (by simpa only [queryScore_pure] using hra)
    rw [queryScore_pure] at hw
    simpa [R] using hw
  exact native_full_from_score_trees lam δ ζ u K L δ0 τ R hlam hz hL hδ0 hτ hO34 hn e (5*n) htrees

#print axioms native_direct_outer_from_cover
end
end O35Formal

