import FiniteStats
import TripleCompose
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem nativeReportLoss_eq_dist (m : Model) (y : NativeReportSpace) :
    nativeReportLoss m y = nativeModelDistance m (coordModel y) := rfl

theorem coordModel_physical (y : NativeReportSpace) : physicalTruth (coordModel y) :=
  fun i => (y.2 i).property

theorem native_dist_triangle (a b c : Model) (ha : physicalTruth a)
    (hb : physicalTruth b) (hc : physicalTruth c) :
    nativeModelDistance a c ≤ nativeModelDistance a b + nativeModelDistance b c := by
  have h := nativeModelDistance_report_triangle a c (reportOf (modelCoord b hb)) ha hc
  change nativeModelDistance a c ≤ nativeReportLoss a (modelCoord b hb) +
    nativeReportLoss c (modelCoord b hb) at h
  rwa [modelCoord_loss_eq_dist,modelCoord_loss_eq_dist,nativeModelDistance_symm c b] at h

def separatedReports (D : ℝ) (y z : NativeReportSpace) : ℝ :=
  if D/4 ≤ nativeModelDistance (coordModel y) (coordModel z) then 1 else 0

theorem separatedReports_lower (D : ℝ) (m m' : Model)
    (hm : physicalTruth m) (hm' : physicalTruth m')
    (hd : D/2 ≤ nativeModelDistance m m') (y z : NativeReportSpace) :
    reportNear m (D/8) y * reportNear m' (D/8) z ≤ separatedReports D y z := by
  unfold reportNear separatedReports
  split <;> rename_i hy
  · split <;> rename_i hz
    · have h1 := native_dist_triangle m (coordModel y) m' hm (coordModel_physical y) hm'
      have h2 := native_dist_triangle (coordModel y) (coordModel z) m'
        (coordModel_physical y) (coordModel_physical z) hm'
      rw [nativeReportLoss_eq_dist] at hy hz
      rw [nativeModelDistance_symm (coordModel z) m'] at h2
      rw [if_pos (show D/4 ≤ nativeModelDistance (coordModel y) (coordModel z) by linarith)]
      norm_num
    · split <;> norm_num
  · split <;> split <;> norm_num

theorem separatedReports_loss (D : ℝ) (m : Model) (hm : physicalTruth m)
    (y z : NativeReportSpace) (h : D/4 ≤ nativeModelDistance (coordModel y) (coordModel z)) :
    D/8 ≤ (nativeReportLoss m y + nativeReportLoss m z)/2 := by
  have ht := native_dist_triangle (coordModel y) m (coordModel z)
    (coordModel_physical y) hm (coordModel_physical z)
  rw [nativeModelDistance_symm (coordModel y) m] at ht
  rw [nativeReportLoss_eq_dist,nativeReportLoss_eq_dist]
  linarith

theorem finiteReportStat_add {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (w : World lam δ ζ u K) (f g : NativeReportSpace → ℝ) :
    finiteReportStat A a w (fun y => f y+g y) =
      finiteReportStat A a w f+finiteReportStat A a w g := by
  unfold finiteReportStat
  simp_rw [fullRisk_add',mul_add,Finset.sum_add_distrib]

theorem finiteReportStat_scale {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (w : World lam δ ζ u K) (b : ℝ) (f : NativeReportSpace → ℝ) :
    finiteReportStat A a w (fun y => b*f y)=b*finiteReportStat A a w f := by
  unfold finiteReportStat
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [fullRisk_mul']
  ring

theorem finiteReportStat_const {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (hs : ∑ t∈A,a t=1) (w : World lam δ ζ u K) (b : ℝ) :
    finiteReportStat A a w (fun _ => b)=b := by
  unfold finiteReportStat
  simp_rw [fullRisk_const']
  rw [←Finset.sum_mul,hs,one_mul]

theorem finiteReportStat_separation {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (ha : ∀ t∈A,0≤a t) (hs : ∑ t∈A,a t=1)
    (hlam : 0≤lam) (hδ : 0≤δ) (hz : 0<ζ ∧ ζ<1/2)
    (D ε : ℝ) (hD : 0<D) (he : ε≤D/16)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : D≤nativeModelDistance m0 m1)
    (hRisk : ∀ w : World lam δ ζ u K,finiteReportStat A a w (nativeReportLoss w.truth)≤ε)
    (w : World lam δ ζ u K) :
    (ζ/(1-ζ))^n/4 ≤ finiteReportStat A a w
      (fun y => finiteReportStat A a w (separatedReports D y)) := by
  let p := (ζ/(1-ζ))^n
  have hp : 0≤p := pow_nonneg (div_nonneg hz.1.le (by linarith [hz.2])) _
  obtain ⟨w',hw'⟩ := native_remote_truth lam δ ζ u K hlam hδ D m0 m1 hm0 hm1 hsep w
  have hB (v : World lam δ ζ u K) : 1/2≤finiteReportStat A a v (reportNear v.truth (D/8)) := by
    have h := finiteReportStat_near_lower A a ha hs v ⟨hz.1.le,hz.2⟩ (D/8) ε (by linarith) (hRisk v)
    have hh : ε/(D/8)≤1/2 := (div_le_iff₀ (by linarith : 0<D/8)).2 (by linarith)
    linarith
  have hT := finiteReportStat_transfer A a ha w w' hz (reportNear w'.truth (D/8)) (by
    intro y; unfold reportNear; split <;> norm_num)
  have hfar : p/2≤finiteReportStat A a w (reportNear w'.truth (D/8)) := by
    have hM := mul_le_mul_of_nonneg_left (hB w') hp
    dsimp [p] at hM ⊢
    linarith
  have hnear := hB w
  have hin (y : NativeReportSpace) :
      reportNear w.truth (D/8) y * finiteReportStat A a w (reportNear w'.truth (D/8)) ≤
        finiteReportStat A a w (separatedReports D y) := by
    rw [←finiteReportStat_scale]
    exact finiteReportStat_mono A a ha w ⟨hz.1.le,hz.2⟩ _ _ (separatedReports_lower D w.truth w'.truth
      (admissible_truth lam _ hlam w.margin) (admissible_truth lam _ hlam w'.margin) hw' y)
  have hout := finiteReportStat_mono A a ha w ⟨hz.1.le,hz.2⟩ _ _ hin
  have heq : (fun y => reportNear w.truth (D/8) y * finiteReportStat A a w (reportNear w'.truth (D/8))) =
      (fun y => finiteReportStat A a w (reportNear w'.truth (D/8))*reportNear w.truth (D/8) y) := by
    funext y; ring
  rw [heq,finiteReportStat_scale] at hout
  exact le_trans (by change p/4 ≤ _; nlinarith [mul_nonneg (sub_nonneg.mpr hfar) (sub_nonneg.mpr hnear)]) hout

#print axioms native_dist_triangle
#print axioms separatedReports_lower
#print axioms separatedReports_loss
#print axioms finiteReportStat_separation
end
end O35Formal

