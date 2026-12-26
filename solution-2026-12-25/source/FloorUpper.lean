import NativeFloor
open Set MeasureTheory
namespace O35Formal
noncomputable section

theorem native_graph_center {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (r : ℝ) (hr : 0 ≤ r) (b : Bool)
    (hdiam : ∀ w w' : World lam δ ζ u K, w.truth.graph=graphOfBit b →
      w'.truth.graph=graphOfBit b → diam3 w.truth.theta w'.truth.theta ≤ 2*r) :
    ∃ y : NativeReportSpace, y.1=b ∧
      ∀ w : World lam δ ζ u K, w.truth.graph=graphOfBit b → nativeReportLoss w.truth y ≤ r := by
  let I := {w : World lam δ ζ u K // w.truth.graph=graphOfBit b}
  by_cases hI : Nonempty I
  · letI : Nonempty I := hI
    have hp : ∀ i j : I, 2-(2-diam3 i.val.truth.theta j.val.truth.theta)*1 ≤ r+r := by
      intro i j
      linarith [hdiam i.val j.val i.property j.property]
    obtain ⟨y,hy,hyr⟩ := (physical_pair_cone (fun i : I => i.val.truth.theta) (fun _ => r) 1
      (by norm_num) (fun i => admissible_truth lam i.val.truth hlam i.val.margin)).1 hp
    let Y : NativeReportSpace := (b,fun k => ⟨y k,hy k⟩)
    refine ⟨Y,rfl,?_⟩
    intro w hw
    have hh := hyr (⟨w,hw⟩ : I)
    unfold scaledReportLoss at hh
    change 1-1+diam3 y (fun k => 1*w.truth.theta k) ≤ r at hh
    simp only [sub_self,one_mul,zero_add] at hh
    unfold nativeReportLoss physicalLoss
    have hG : w.truth.graph = (reportOf Y).graph := hw
    rw [if_pos hG]
    exact (show diam3 w.truth.theta y ≤ r by rwa [diam3_symm])
  · refine ⟨(b,fun _ => ⟨0,by norm_num⟩),rfl,?_⟩
    intro w hw
    exact (hI ⟨⟨w,hw⟩⟩).elim

theorem native_two_graph_radius_upper (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (r0 r1 : ℝ) (hr0 : 0 ≤ r0 ∧ r0 < 1)
    (hr1 : 0 ≤ r1 ∧ r1 < 1)
    (h0 : ∀ w w' : World lam δ ζ u K, w.truth.graph=graphOfBit false →
      w'.truth.graph=graphOfBit false → diam3 w.truth.theta w'.truth.theta ≤ 2*r0)
    (h1 : ∀ w w' : World lam δ ζ u K, w.truth.graph=graphOfBit true →
      w'.truth.graph=graphOfBit true → diam3 w.truth.theta w'.truth.theta ≤ 2*r1) :
    nativeFeasible lam δ ζ u K (1-(1-r0)*(1-r1)/(2-r0-r1)) 0 := by
  classical
  obtain ⟨y0,hy0,hY0⟩ := native_graph_center hlam r0 hr0.1 false h0
  obtain ⟨y1,hy1,hY1⟩ := native_graph_center hlam r1 hr1.1 true h1
  have hne : y0 ≠ y1 := by intro h; rw [h,hy1] at hy0; contradiction
  let w := (1-r1)/(2-r0-r1)
  have hd : 0 < 2-r0-r1 := by linarith [hr0.2,hr1.2]
  have hw : 0 ≤ w := div_nonneg (by linarith [hr1.2]) hd.le
  have hw1 : w ≤ 1 := (div_le_iff₀ hd).2 (by linarith [hr0.2])
  let t0 : NativePurePolicy 0 := y0
  let t1 : NativePurePolicy 0 := y1
  have htne : t0 ≠ t1 := hne
  let p := fun y : NativePurePolicy 0 => if y=t0 then w else 1-w
  let S : Finset (NativePurePolicy 0) := insert t0 {t1}
  have hmem : t0 ∉ ({t1}:Finset (NativePurePolicy 0)) := by simpa only [Finset.mem_singleton] using htne
  have hp : ∀ y ∈ S, 0 ≤ p y := by intro y hy; unfold p; split <;> linarith
  have hs : ∑ y ∈ S,p y=1 := by
    change (∑ y ∈ insert t0 ({t1}:Finset (NativePurePolicy 0)),p y)=1
    rw [Finset.sum_insert hmem,Finset.sum_singleton]
    simp [p,Ne.symm htne]
  refine ⟨finiteLaw S p hp hs,?_⟩
  intro v
  unfold nativeExpectedRisk
  rw [finiteLaw_integral]
  change (∑ t ∈ insert t0 ({t1}:Finset (NativePurePolicy 0)),p t*nativeFullRisk v 0 t) ≤ _
  rw [Finset.sum_insert hmem,Finset.sum_singleton]
  simp only [p,if_pos rfl,if_neg (Ne.symm htne)]
  change w*nativeReportLoss v.truth y0+(1-w)*nativeReportLoss v.truth y1 ≤ _
  have hwden : w*(2-r0-r1)=1-r1 := by dsimp [w]; field_simp
  have htarget : (1-r0)*(1-r1)/(2-r0-r1)=w*(1-r0) := by dsimp [w]; ring
  rw [htarget]
  cases hg : v.truth.graph with
  | xy =>
    have hY := hY1 v (by simp [graphOfBit,hg])
    have hwrong : nativeReportLoss v.truth y0=1 := by
      unfold nativeReportLoss physicalLoss reportOf
      simp [graphOfBit,hy0,hg]
    rw [hwrong]
    have hh := mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hw1)
    nlinarith [hwden]
  | yx =>
    have hY := hY0 v (by simp [graphOfBit,hg])
    have hwrong : nativeReportLoss v.truth y1=1 := by
      unfold nativeReportLoss physicalLoss reportOf
      simp [graphOfBit,hy1,hg]
    rw [hwrong]
    have hh := mul_le_mul_of_nonneg_left hY hw
    nlinarith

#print axioms native_graph_center
#print axioms native_two_graph_radius_upper
end
end O35Formal
