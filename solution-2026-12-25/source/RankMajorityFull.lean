import RankFull
import MajorityCompile
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- One physical report combines the public rank trees with actual repeated
queries. The risk bound holds for each full persistent world, with its own
charge computed using exactly that world's observed response law. -/
theorem native_majority_rank_full (lam δ ζ : ℝ) (u : Utility) (K : Set Model) (L δ0 τ h : ℝ)
    (hlam : 0 < lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (hL : 0 ≤ L) (hδ0 : 0 < δ0)
    (hτ : 0 < τ) (hO34 : O34Local lam u K L δ0)
    (hn : ∃ m ∈ K, admissible lam m)
    (e : Fin 16 ≃ (Fin 4 × Fin 4)) (n : ℕ) (c : Fin 16 → ℕ → ℝ)
    (hc : ∀ l, Monotone (c l)) (probe : Fin 16 → ℝ → NativeLabel)
    (hcover : ∀ m ∈ K, admissible lam m → ∀ l, ∃ i : ℕ, i < 2^n ∧
      |score (gap u) m (e l).1 (e l).2-c l i| ≤ h) :
    ∃ t : NativePurePolicy ((5*n)*16), ∀ w : World lam δ ζ u K,
      nativeFullRisk w ((5*n)*16) t ≤ max (L/4) (1/(4*δ0))*
        (2*(∑ l : Fin 16, (h+rankCharge (fun q => majorityFive (nativeLabelMean w q))
          (probe l) (c l) (score (gap u) w.truth (e l).1 (e l).2) n 0))+τ) := by
  classical
  obtain ⟨decode,hd⟩ := native_score_decoder lam u K L δ0 τ hlam.le hL hδ0 hτ hO34 hn e
  let tree := fun l : Fin 16 => majorityCompile n (rankTree (probe l) (c l) n 0)
  let t := batchFullTree (5*n) 16 tree
  refine ⟨mapFullTree decode ((5*n)*16) t,?_⟩
  intro w
  let C := max (L/4) (1/(4*δ0))
  have hC : 0 ≤ C := le_trans (by positivity : 0 ≤ L/4) (le_max_left _ _)
  let p := nativeLabelMean w
  let pp := fun q => majorityFive (p q)
  have hp : ∀ q, 0 ≤ pp q ∧ pp q ≤ 1 := fun q =>
    ⟨(majorityFive_errorBound _ (nativeLabelMean_bounds w hz q)).1,
     (majorityFive_errorBound _ (nativeLabelMean_bounds w hz q)).2.1⟩
  have htree : ∀ l : Fin 16, fullRisk p
        (fun y => |score (gap u) w.truth (e l).1 (e l).2-y|) (5*n) (tree l) ≤
      h+rankCharge pp (probe l) (c l) (score (gap u) w.truth (e l).1 (e l).2) n 0 := by
    intro l
    obtain ⟨i,hi,hclose⟩ := hcover w.truth w.in_locus w.margin l
    change fullRisk p _ (5*n) (majorityCompile n _) ≤ _
    rw [majorityCompile_risk]
    have hr := rankTree_weighted_charge pp hp (probe l) (c l) (hc l)
      (score (gap u) w.truth (e l).1 (e l).2) n 0 i (Nat.zero_le _) (by simpa using hi)
    change fullRisk pp _ n _ ≤ _
    linarith
  unfold nativeFullRisk
  rw [mapFullRisk]
  have hb := fullRisk_mono' p (nativeLabelMean_bounds w hz)
    (fun y => nativeReportLoss w.truth (decode y)) (fun y => C*(2*scoreError u e w.truth y+τ))
    (fun z => hd z w.truth w.in_locus w.margin) ((5*n)*16) t
  refine hb.trans ?_
  rw [fullRisk_mul',fullRisk_add',fullRisk_mul',fullRisk_const']
  apply mul_le_mul_of_nonneg_left _ hC
  unfold scoreError
  rw [fullRisk_sum']
  have hs : ∑ l : Fin 16, fullRisk p
      (fun y : Fin 16 → ℝ => |score (gap u) w.truth (e l).1 (e l).2-y l|) ((5*n)*16) t
      ≤ ∑ l : Fin 16, (h+rankCharge pp (probe l) (c l)
        (score (gap u) w.truth (e l).1 (e l).2) n 0) := by
    calc
      _ = ∑ l : Fin 16, fullRisk p (fun y => |score (gap u) w.truth (e l).1 (e l).2-y|) (5*n) (tree l) :=
        Finset.sum_congr rfl (fun l _ => batchCoordinateRisk _ _ (5*n) 16 tree l)
      _ ≤ _ := Finset.sum_le_sum (fun l _ => htree l)
  linarith

#print axioms native_majority_rank_full
end
end O35Formal

