import SeparatedReports
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def rescueSelect (D : ℝ) (b : Bool) (y z v : NativeReportSpace) : NativeReportSpace :=
  if D/4≤nativeModelDistance (coordModel y) (coordModel z) then v else
    if b then y else z

theorem fullRisk_sum_rescue {Q Y I : Type} (p : Q → ℝ) (S : Finset I) (f : I → Y → ℝ)
    (n : ℕ) (t : FullTree Q Y n) :
    fullRisk p (fun y => ∑ i∈S,f i y) n t = ∑ i∈S,fullRisk p (f i) n t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fullRisk_const']
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi,fullRisk_add',ih]

theorem finiteReportStat_sum {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ} {I : Type}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (w : World lam δ ζ u K) (S : Finset I) (f : I → NativeReportSpace → ℝ) :
    finiteReportStat A a w (fun y => ∑ i∈S,f i y)=∑ i∈S,finiteReportStat A a w (f i) := by
  unfold finiteReportStat
  simp_rw [fullRisk_sum_rescue,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem finiteReportStat_rescue_conditional {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (hs : ∑ t∈A,a t=1) (w : World lam δ ζ u K) (hlam : 0≤lam)
    (D ε : ℝ) (he : ε≤D/16)
    (hr : finiteReportStat A a w (nativeReportLoss w.truth)≤ε)
    (y z : NativeReportSpace) :
    (finiteReportStat A a w (fun v => nativeReportLoss w.truth (rescueSelect D true y z v)) +
      finiteReportStat A a w (fun v => nativeReportLoss w.truth (rescueSelect D false y z v)))/2
    ≤ (nativeReportLoss w.truth y+nativeReportLoss w.truth z)/2 -
      (D/16)*separatedReports D y z := by
  unfold rescueSelect separatedReports
  split
  · rename_i h
    have hL := separatedReports_loss D w.truth (admissible_truth lam _ hlam w.margin) y z h
    linarith
  · simp only [if_true,if_false,finiteReportStat_const A a hs w]
    ring_nf
    exact le_refl _

theorem finiteReportStat_pair_gain {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (ha : ∀ t∈A,0≤a t) (hs : ∑ t∈A,a t=1)
    (hlam : 0≤lam) (hz : 0≤ζ ∧ ζ<1/2)
    (D ε p : ℝ) (hD : 0<D) (he : ε≤D/16)
    (w : World lam δ ζ u K)
    (hr : finiteReportStat A a w (nativeReportLoss w.truth)≤ε)
    (hsep : p/4≤finiteReportStat A a w (fun y => finiteReportStat A a w (separatedReports D y))) :
    finiteReportStat A a w (fun y => finiteReportStat A a w (fun z =>
      (finiteReportStat A a w (fun v => nativeReportLoss w.truth (rescueSelect D true y z v)) +
      finiteReportStat A a w (fun v => nativeReportLoss w.truth (rescueSelect D false y z v)))/2))
      ≤ ε-D*p/64 := by
  let E := finiteReportStat A a w
  let l := nativeReportLoss w.truth
  have h1 (y : NativeReportSpace) := finiteReportStat_mono A a ha w hz _ _
    (finiteReportStat_rescue_conditional A a hs w hlam D ε he hr y)
  have h2 := finiteReportStat_mono A a ha w hz _ _ h1
  have hEq (y : NativeReportSpace) :
    (fun z => (l y+l z)/2-D/16*separatedReports D y z) =
    (fun z => (l y/2+(1/2)*l z)+(-D/16)*separatedReports D y z) := by
    funext z; ring
  have hi (y : NativeReportSpace) :
      E (fun z => (l y+l z)/2-D/16*separatedReports D y z) =
      l y/2+(1/2)*E l+(-D/16)*E (separatedReports D y) := by
    rw [hEq,show E=finiteReportStat A a w from rfl,finiteReportStat_add,
      finiteReportStat_affine A a hs w,finiteReportStat_scale]
  change E (fun y => E (fun z => _)) ≤ E (fun y => E (fun z => (l y+l z)/2-D/16*separatedReports D y z)) at h2
  simp_rw [hi] at h2
  have hEq2 : (fun y => l y/2+(1/2)*E l+(-D/16)*E (separatedReports D y)) =
      (fun y => ((1/2)*E l+(1/2)*l y)+(-D/16)*E (separatedReports D y)) := by
    funext y; ring
  rw [hEq2,show E=finiteReportStat A a w from rfl,finiteReportStat_add,
    finiteReportStat_affine A a hs w,finiteReportStat_scale] at h2
  have hh := mul_le_mul_of_nonneg_left hsep (show 0≤D/16 by positivity)
  linarith

#print axioms finiteReportStat_rescue_conditional
#print axioms finiteReportStat_pair_gain
end
end O35Formal

