import RankFull
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Any uniformly valid public sixteen-coordinate score policy gives one
physical report via the original O34 inverse. It is not permissible to
choose a different continuation after seeing a hidden table. -/
theorem native_full_from_score_trees (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (L δ0 τ R : ℝ) (hlam : 0 < lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (hL : 0 ≤ L)
    (hδ0 : 0 < δ0) (hτ : 0 < τ) (hO34 : O34Local lam u K L δ0)
    (hn : ∃ m ∈ K, admissible lam m)
    (e : Fin 16 ≃ (Fin 4 × Fin 4)) (n : ℕ)
    (hscore : ∀ j : Fin 16,∃ t : FullTree NativeLabel ℝ n,
      ∀ w : World lam δ ζ u K, fullRisk (nativeLabelMean w)
        (fun y => |score (gap u) w.truth (e j).1 (e j).2-y|) n t ≤ R) :
    ∃ t : NativePurePolicy (n*16),∀ w : World lam δ ζ u K,
      nativeFullRisk w (n*16) t ≤ max (L/4) (1/(4*δ0))*(32*R+τ) := by
  classical
  obtain ⟨decode,hd⟩ := native_score_decoder lam u K L δ0 τ hlam.le hL hδ0 hτ hO34 hn e
  choose tree htree using hscore
  let t := batchFullTree n 16 tree
  refine ⟨mapFullTree decode (n*16) t,?_⟩
  intro w
  let C := max (L/4) (1/(4*δ0))
  have hC : 0 ≤ C := le_trans (by positivity : 0 ≤ L/4) (le_max_left _ _)
  unfold nativeFullRisk
  rw [mapFullRisk]
  have hb := fullRisk_mono' (nativeLabelMean w) (nativeLabelMean_bounds w hz)
    (fun y => nativeReportLoss w.truth (decode y)) (fun y => C*(2*scoreError u e w.truth y+τ))
    (fun z => hd z w.truth w.in_locus w.margin) (n*16) t
  refine hb.trans ?_
  rw [fullRisk_mul',fullRisk_add',fullRisk_mul',fullRisk_const']
  apply mul_le_mul_of_nonneg_left _ hC
  unfold scoreError
  rw [fullRisk_sum']
  have hs : ∑ l : Fin 16, fullRisk (nativeLabelMean w)
      (fun y : Fin 16 → ℝ => |score (gap u) w.truth (e l).1 (e l).2-y l|) (n*16) t ≤ 16*R := by
    calc
      _ = ∑ l : Fin 16, fullRisk (nativeLabelMean w)
        (fun y => |score (gap u) w.truth (e l).1 (e l).2-y|) n (tree l) :=
        Finset.sum_congr rfl (fun l _ => batchCoordinateRisk _ _ n 16 tree l)
      _  ≤  ∑ _ : Fin 16,R := Finset.sum_le_sum (fun l _ => htree l w)
      _ = _ := by simp
  linarith

#print axioms native_full_from_score_trees
end
end O35Formal

