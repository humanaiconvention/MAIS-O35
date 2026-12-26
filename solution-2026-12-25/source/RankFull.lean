import BatchTree
import O34Bridge
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def scoreError (u : Utility) (e : Fin 16 ≃ (Fin 4 × Fin 4))
    (m : Model) (z : Fin 16 → ℝ) : ℝ :=
  ∑ i : Fin 16, |score (gap u) m (e i).1 (e i).2-z i|

theorem scoreError_nonneg (u : Utility) (e : Fin 16 ≃ (Fin 4 × Fin 4))
    (m : Model) (z : Fin 16 → ℝ) : 0 ≤ scoreError u e m z := by
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem modelCoord_loss_eq_dist (m m' : Model) (hm' : physicalTruth m') :
    nativeReportLoss m (modelCoord m' hm')=nativeModelDistance m m' := by
  have hh := coordModel_modelCoord m' hm'
  change (if m.graph=(coordModel (modelCoord m' hm')).graph then
    diam3 m.theta (coordModel (modelCoord m' hm')).theta else 1)=_
  rw [hh]; rfl

/-- A single approximate public nearest-score report works for all worlds at
once. No actual true-model label appears in the decoder. -/
theorem native_score_decoder (lam : ℝ) (u : Utility) (K : Set Model) (L δ0 τ : ℝ)
    (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hδ0 : 0 < δ0) (hτ : 0 < τ)
    (hO34 : O34Local lam u K L δ0)
    (hn : ∃ m ∈ K, admissible lam m)
    (e : Fin 16 ≃ (Fin 4 × Fin 4)) :
    ∃ decode : (Fin 16 → ℝ) → NativeReportSpace,
      ∀ z m, m ∈ K → admissible lam m →
        nativeReportLoss m (decode z) ≤ max (L/4) (1/(4*δ0))*(2*scoreError u e m z+τ) := by
  classical
  let S := {m | m ∈ K ∧ admissible lam m}
  have hS : S.Nonempty := by obtain ⟨m,hm,ha⟩ := hn; exact ⟨m,hm,ha⟩
  have hnear : ∀ z : Fin 16 → ℝ, ∃ m' ∈ S,
      ∀ m ∈ S, scoreError u e m' z ≤ scoreError u e m z+τ := by
    intro z
    let V := (fun m => scoreError u e m z) '' S
    have hV : V.Nonempty := hS.image _
    have hB : BddBelow V := ⟨0,by
      rintro v ⟨m,hm,rfl⟩
      exact scoreError_nonneg u e m z⟩
    obtain ⟨a,ha,hlt⟩ := exists_lt_of_csInf_lt hV (show sInf V < sInf V+τ by linarith)
    obtain ⟨m',hm',rfl⟩ := ha
    refine ⟨m',hm',?_⟩
    intro m hm
    have hle := csInf_le hB (show scoreError u e m z ∈ V from ⟨m,hm,rfl⟩)
    linarith
  choose select hselect hnear using hnear
  refine ⟨fun z => modelCoord (select z) (admissible_truth lam _ hlam (hselect z).2),?_⟩
  intro z m hm ha
  rw [modelCoord_loss_eq_dist]
  have hne := hnear z m ⟨hm,ha⟩
  have hd : ∀ i j, |score (gap u) m i j-score (gap u) (select z) i j|
      ≤ 2*scoreError u e m z+τ := by
    intro i j
    let k := e.symm (i,j)
    have hk : e k=(i,j) := e.apply_symm_apply _
    have h1 : |score (gap u) m i j-z k| ≤ scoreError u e m z := by
      have h := Finset.single_le_sum (f := fun l : Fin 16 => |score (gap u) m (e l).1 (e l).2-z l|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ k)
      simpa [hk,scoreError] using h
    have h2 : |score (gap u) (select z) i j-z k| ≤ scoreError u e (select z) z := by
      have h := Finset.single_le_sum (f := fun l : Fin 16 => |score (gap u) (select z) (e l).1 (e l).2-z l|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ k)
      simpa [hk,scoreError] using h
    have ht := abs_sub_le (score (gap u) m i j) (z k) (score (gap u) (select z) i j)
    rw [abs_sub_comm (z k)] at ht
    linarith
  exact O34_inverse_score lam u K L δ0 hlam hL hδ0 hO34 m (select z) ⟨hm,ha⟩
    (hselect z) _ (by linarith [scoreError_nonneg u e m z]) hd

/-- Full physical score rank recovery, original zero regret and zero noise.
The public center arrays can cover any admissible compact locus, including
both graphs. All sixteen blocks are combined before one physical report. -/
theorem native_rank_full_recovery (lam : ℝ) (u : Utility) (K : Set Model) (L δ0 τ h : ℝ)
    (hlam : 0 < lam) (hu : utilityAdmissible lam u) (hL : 0 ≤ L) (hδ0 : 0 < δ0)
    (hτ : 0 < τ) (hh : 0 ≤ h) (hO34 : O34Local lam u K L δ0)
    (hn : ∃ m ∈ K, admissible lam m)
    (e : Fin 16 ≃ (Fin 4 × Fin 4)) (n : ℕ) (c : Fin 16 → ℕ → ℝ)
    (hc : ∀ l, Monotone (c l)) (hcb : ∀ l i, -1 ≤ c l i ∧ c l i ≤ 1)
    (hcover : ∀ m ∈ K, admissible lam m → ∀ l, ∃ i : ℕ, i < 2^n ∧
      |score (gap u) m (e l).1 (e l).2-c l i| ≤ h) :
    ∃ t : NativePurePolicy (n*16), ∀ w : World lam 0 0 u K,
      nativeFullRisk w (n*16) t ≤ max (L/4) (1/(4*δ0))*(32*(h+2*τ*n)+τ) := by
  classical
  obtain ⟨decode,hd⟩ := native_score_decoder lam u K L δ0 τ hlam.le hL hδ0 hτ hO34 hn e
  have htrees : ∀ l : Fin 16, ∃ t : FullTree NativeLabel ℝ n,
      ∀ w : World lam 0 0 u K, fullRisk (nativeLabelMean w)
        (fun y => |score (gap u) w.truth (e l).1 (e l).2-y|) n t ≤ h+2*τ*n := by
    intro l
    obtain ⟨t,ht⟩ := native_rank_score_search lam u hu hlam K
      (pureQuery (e l).1 (e l).2) τ hτ (c l) (hc l) (hcb l) n
    refine ⟨t,?_⟩
    intro w
    obtain ⟨i,hi,hh⟩ := hcover w.truth w.in_locus w.margin l
    have hr := ht w i hi
    rw [queryScore_pure] at hr
    linarith
  choose tree htree using htrees
  let t := batchFullTree n 16 tree
  refine ⟨mapFullTree decode (n*16) t,?_⟩
  intro w
  let C := max (L/4) (1/(4*δ0))
  have hC : 0 ≤ C := le_trans (by positivity : 0 ≤ L/4) (le_max_left _ _)
  unfold nativeFullRisk
  rw [mapFullRisk]
  have hb := fullRisk_mono' (nativeLabelMean w) (nativeLabelMean_bounds w (by norm_num))
    (fun y => nativeReportLoss w.truth (decode y)) (fun y => C*(2*scoreError u e w.truth y+τ))
    (fun z => hd z w.truth w.in_locus w.margin) (n*16) t
  change fullRisk (nativeLabelMean w) _ (n*16) t ≤ _
  refine hb.trans ?_
  rw [fullRisk_mul',fullRisk_add',fullRisk_mul',fullRisk_const']
  apply mul_le_mul_of_nonneg_left _ hC
  unfold scoreError
  rw [fullRisk_sum']
  have hs : ∑ l : Fin 16, fullRisk (nativeLabelMean w)
      (fun y : Fin 16 → ℝ => |score (gap u) w.truth (e l).1 (e l).2-y l|) (n*16) t
      ≤ 16*(h+2*τ*n) := by
    calc
      _ = ∑ l : Fin 16, fullRisk (nativeLabelMean w)
        (fun y => |score (gap u) w.truth (e l).1 (e l).2-y|) n (tree l) :=
        Finset.sum_congr rfl (fun l _ => batchCoordinateRisk _ _ n 16 tree l)
      _ ≤ ∑ _ : Fin 16, (h+2*τ*n) := Finset.sum_le_sum (fun l _ => htree l w)
      _ = _ := by simp; ring
  linarith

#print axioms native_score_decoder
#print axioms native_rank_full_recovery
end
end O35Formal

