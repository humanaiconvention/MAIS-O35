import NoiseTransfer
import FiniteSupport
import O35Diameter
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def finiteReportStat {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (w : World lam δ ζ u K) (f : NativeReportSpace → ℝ) : ℝ :=
  ∑ t∈A,a t*fullRisk (nativeLabelMean w) f n t

theorem finiteReportStat_mono {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (ha : ∀ t∈A,0 ≤ a t) (w : World lam δ ζ u K) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (f g : NativeReportSpace → ℝ) (h : ∀ y,f y ≤ g y) :
    finiteReportStat A a w f ≤ finiteReportStat A a w g := by
  unfold finiteReportStat
  exact Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left
    (fullRisk_mono' (nativeLabelMean w) (nativeLabelMean_bounds w hz) f g h n t) (ha t ht))

theorem finiteReportStat_affine {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (hs : ∑ t∈A,a t=1) (w : World lam δ ζ u K)
    (b c : ℝ) (f : NativeReportSpace → ℝ) :
    finiteReportStat A a w (fun y => b+c*f y)=b+c*finiteReportStat A a w f := by
  unfold finiteReportStat
  simp_rw [fullRisk_add',fullRisk_const',fullRisk_mul',mul_add]
  rw [Finset.sum_add_distrib]
  have hs1 : (∑ t∈A,a t*b)=b := by rw [←Finset.sum_mul,hs,one_mul]
  have hs2 : (∑ t∈A,a t*(c*fullRisk (nativeLabelMean w) f n t))=
      c*(∑ t∈A,a t*fullRisk (nativeLabelMean w) f n t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  rw [hs1,hs2]

def reportNear (m : Model) (r : ℝ) (y : NativeReportSpace) : ℝ :=
  if nativeReportLoss m y ≤ r then 1 else 0

theorem finiteReportStat_near_lower {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (ha : ∀ t∈A,0 ≤ a t) (hs : ∑ t∈A,a t=1)
    (w : World lam δ ζ u K) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (r ε : ℝ) (hr : 0 < r)
    (hRisk : finiteReportStat A a w (nativeReportLoss w.truth) ≤ ε) :
    1-ε/r ≤ finiteReportStat A a w (reportNear w.truth r) := by
  have hpoint (y : NativeReportSpace) : r+(-r)*reportNear w.truth r y ≤ nativeReportLoss w.truth y := by
    unfold reportNear
    split
    · ring_nf
      exact physicalLoss_nonneg w.truth (reportOf y)
    · rename_i h
      linarith
  have h := finiteReportStat_mono A a ha w hz _ _ hpoint
  rw [finiteReportStat_affine A a hs w r (-r) (reportNear w.truth r)] at h
  have hh : r*(1-finiteReportStat A a w (reportNear w.truth r)) ≤ ε := by linarith
  have h' := (le_div_iff₀ hr).2 (show (1-finiteReportStat A a w (reportNear w.truth r))*r ≤ ε by nlinarith)
  linarith
theorem finiteReportStat_transfer {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (ha : ∀ t∈A,0≤a t) (w w' : World lam δ ζ u K) (hz : 0<ζ ∧ ζ<1/2)
    (f : NativeReportSpace → ℝ) (hf : ∀ y,0≤f y) :
    (ζ/(1-ζ))^n*finiteReportStat A a w' f≤finiteReportStat A a w f := by
  unfold finiteReportStat
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have h := mul_le_mul_of_nonneg_left (native_noise_report_transfer w w' hz f hf n t) (ha t ht)
  nlinarith

theorem native_remote_truth (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0≤lam) (hδ : 0≤δ) (D : ℝ)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : D≤nativeModelDistance m0 m1) (w : World lam δ ζ u K) :
    ∃ w' : World lam δ ζ u K,D/2≤nativeModelDistance w.truth w'.truth := by
  let w0 := optimalWorld (ζ:=ζ) (u:=u) hδ m0 hm0.1 hm0.2
  let w1 := optimalWorld (ζ:=ζ) (u:=u) hδ m1 hm1.1 hm1.2
  by_cases h0 : D/2≤nativeModelDistance w.truth m0
  · exact ⟨w0,h0⟩
  · have htri := nativeModelDistance_report_triangle m0 m1
      (reportOf (modelCoord w.truth (admissible_truth lam _ hlam w.margin)))
      (admissible_truth lam _ hlam hm0.2) (admissible_truth lam _ hlam hm1.2)
    change nativeModelDistance m0 m1≤nativeReportLoss m0 (modelCoord w.truth (admissible_truth lam _ hlam w.margin))+
      nativeReportLoss m1 (modelCoord w.truth (admissible_truth lam _ hlam w.margin)) at htri
    rw [modelCoord_loss_eq_dist,modelCoord_loss_eq_dist,nativeModelDistance_symm m0 w.truth,
      nativeModelDistance_symm m1 w.truth] at htri
    exact ⟨w1,by change D/2≤nativeModelDistance w.truth m1; linarith⟩

/-- The pair of independent copies in the strict target refinement has a
uniformly positive chance of producing separated reports, even in the
least favorable persistent legal world. We expose the two marginal
probabilities here; the product is from independent private seeds and
fresh reads, not independent hidden tables. -/
theorem finiteReportStat_remote_pair {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (ha : ∀ t∈A,0≤a t) (hs : ∑ t∈A,a t=1)
    (hlam : 0≤lam) (hδ : 0≤δ) (hz : 0<ζ ∧ ζ<1/2)
    (D ε : ℝ) (hD : 0<D) (he : ε≤D/32)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : D≤nativeModelDistance m0 m1)
    (hRisk : ∀ w : World lam δ ζ u K,finiteReportStat A a w (nativeReportLoss w.truth)≤ε)
    (w : World lam δ ζ u K) :
    ∃ w' : World lam δ ζ u K,D/2≤nativeModelDistance w.truth w'.truth ∧
      3/4≤finiteReportStat A a w (reportNear w.truth (D/8)) ∧
      (3/4)*(ζ/(1-ζ))^n≤finiteReportStat A a w (reportNear w'.truth (D/8)) := by
  obtain ⟨w',hw'⟩ := native_remote_truth lam δ ζ u K hlam hδ D m0 m1 hm0 hm1 hsep w
  have hB : ∀ v : World lam δ ζ u K,3/4≤finiteReportStat A a v (reportNear v.truth (D/8)) := by
    intro v
    have h := finiteReportStat_near_lower A a ha hs v ⟨hz.1.le,hz.2⟩ (D/8) ε (by linarith) (hRisk v)
    have hh : ε/(D/8)≤1/4 := (div_le_iff₀ (by linarith : 0<D/8)).2 (by linarith)
    linarith
  have hT := finiteReportStat_transfer A a ha w w' hz (reportNear w'.truth (D/8)) (by
    intro y; unfold reportNear; split <;> norm_num)
  have hpow : 0≤(ζ/(1-ζ))^n := pow_nonneg (div_nonneg hz.1.le (by linarith [hz.2])) _
  have hM := mul_le_mul_of_nonneg_left (hB w') hpow
  refine ⟨w',hw',hB w,?_⟩
  linarith [hT,hM]

#print axioms finiteReportStat_near_lower
#print axioms finiteReportStat_transfer
#print axioms native_remote_truth
#print axioms finiteReportStat_remote_pair
end
end O35Formal

