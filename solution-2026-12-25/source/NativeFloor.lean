import MatchingAcquisition
open Set MeasureTheory Filter
namespace O35Formal
noncomputable section

/-- Every pair sharing its entire observed table gives a lower bound against
an unrestricted, privately randomized native policy. -/
theorem native_pair_floor {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (w w' : World lam δ ζ u K)
    (hp : ∀ q, w.observed q = w'.observed q)
    (ε : ℝ) (n : ℕ) (hf : nativeFeasible lam δ ζ u K ε n) :
    (if w.truth.graph = w'.truth.graph then diam3 w.truth.theta w'.truth.theta else 1)/2 ≤ ε := by
  let d := if w.truth.graph = w'.truth.graph then diam3 w.truth.theta w'.truth.theta else 1
  have hd1 : d ≤ 1 := by
    dsimp [d]
    split
    · exact diam3_le_one _ _ (admissible_truth lam w.truth hlam w.margin) (admissible_truth lam w'.truth hlam w'.margin)
    · norm_num
  have hmean : nativeLabelMean w = nativeLabelMean w' := by
    funext q
    cases q with
    | none => rfl
    | some q => exact hp q
  have hleaf : ∀ y : NativeReportSpace, d ≤ nativeReportLoss w.truth y+nativeReportLoss w'.truth y := by
    intro y
    unfold nativeReportLoss physicalLoss
    dsimp [d]
    split
    · rename_i hg
      by_cases hy : w.truth.graph = (reportOf y).graph
      · rw [if_pos hy,if_pos (hg.symm.trans hy)]
        exact (diam3_triangle w.truth.theta (reportOf y).theta w'.truth.theta).trans (by
          rw [diam3_symm (reportOf y).theta w'.truth.theta]; exact le_rfl)
      · rw [if_neg hy,if_neg (fun h => hy (hg.trans h))]
        have h := diam3_le_one _ _ (admissible_truth lam w.truth hlam w.margin) (admissible_truth lam w'.truth hlam w'.margin)
        linarith
    · rename_i hg
      by_cases hy : w.truth.graph = (reportOf y).graph
      · rw [if_pos hy,if_neg (fun h => hg (hy.trans h.symm))]
        have h := diam3_nonneg w.truth.theta (reportOf y).theta
        unfold diam3 at h
        linarith
      · rw [if_neg hy]
        split
        · have h := diam3_nonneg w'.truth.theta (reportOf y).theta
          unfold diam3 at h
          linarith
        · norm_num
  have htree : ∀ n (t : NativePurePolicy n), d ≤ nativeFullRisk w n t+nativeFullRisk w' n t := by
    intro k
    induction k with
    | zero => intro t; exact hleaf t
    | succ k ih =>
      intro t
      have hq := nativeLabelMean_bounds w hz t.1
      have ha := ih t.2.1
      have hb := ih t.2.2
      have h0 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq.2)
      have h1 := mul_le_mul_of_nonneg_left hb hq.1
      unfold nativeFullRisk at *
      simp only [fullRisk]
      rw [← hmean]
      rw [← hmean] at h0 h1
      nlinarith
  obtain ⟨μ,hμ⟩ := hf
  let M : Measure (NativePurePolicy n) := μ
  have hI : ∀ v : World lam δ ζ u K, Integrable (nativeFullRisk v n) M := by
    intro v
    apply Integrable.of_bound (nativeFullRisk_continuous v n).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds v hlam hz n t).1]
    exact (nativeFullRisk_bounds v hlam hz n t).2
  have h := integral_mono (integrable_const d) ((hI w).add (hI w')) (htree n)
  change (∫ _ : NativePurePolicy n, d ∂M) ≤ ∫ t : NativePurePolicy n, nativeFullRisk w n t+nativeFullRisk w' n t ∂M at h
  rw [integral_add (hI w) (hI w')] at h
  have hh : d ≤ nativeExpectedRisk w n μ+nativeExpectedRisk w' n μ := by
    simpa [M,nativeExpectedRisk] using h
  change d/2 ≤ ε
  linarith [hμ w,hμ w']

#print axioms native_pair_floor
end
end O35Formal
open Set MeasureTheory Filter
namespace O35Formal
noncomputable section

/-- The exact mixed-graph four-truth obstruction persists under arbitrary
private randomization, not merely a finite mixture of policies. -/
theorem native_mixed_floor {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (w0 v0 w1 v1 : World lam δ ζ u K)
    (hp0 : ∀ q, w0.observed q = v0.observed q)
    (hp1 : ∀ q, w0.observed q = w1.observed q)
    (hp2 : ∀ q, w0.observed q = v1.observed q)
    (hg0 : w0.truth.graph = v0.truth.graph)
    (hg1 : w1.truth.graph = v1.truth.graph)
    (hg : w0.truth.graph ≠ w1.truth.graph)
    (ε : ℝ) (n : ℕ) (hf : nativeFeasible lam δ ζ u K ε n) :
    1-(1-diam3 w0.truth.theta v0.truth.theta/2)*(1-diam3 w1.truth.theta v1.truth.theta/2)/
      (2-diam3 w0.truth.theta v0.truth.theta/2-diam3 w1.truth.theta v1.truth.theta/2) ≤ ε := by
  let a := 1-diam3 w0.truth.theta v0.truth.theta/2
  let b := 1-diam3 w1.truth.theta v1.truth.theta/2
  have ha : 0 < a := by
    dsimp [a]
    linarith [diam3_le_one _ _ (admissible_truth lam w0.truth hlam w0.margin) (admissible_truth lam v0.truth hlam v0.margin)]
  have hb : 0 < b := by
    dsimp [b]
    linarith [diam3_le_one _ _ (admissible_truth lam w1.truth hlam w1.margin) (admissible_truth lam v1.truth hlam v1.margin)]
  have heq : ∀ w : World lam δ ζ u K, (∀ q,w0.observed q=w.observed q) → nativeLabelMean w=nativeLabelMean w0 := by
    intro w hw
    funext q
    cases q with
    | none => rfl
    | some q => exact (hw q).symm
  have h0 := heq v0 hp0
  have h1 := heq w1 hp1
  have h2 := heq v1 hp2
  let p := nativeLabelMean w0
  let l0 := nativeReportLoss w0.truth
  let l0' := nativeReportLoss v0.truth
  let l1 := nativeReportLoss w1.truth
  let l1' := nativeReportLoss v1.truth
  let C := 2*(a+b)-2*a*b
  have hleaf : ∀ y : NativeReportSpace, C ≤ b*(l0 y+l0' y)+a*(l1 y+l1' y) := by
    intro y
    have hA := physical_pair_loss w0.truth v0.truth (reportOf y) hg0
    have hB := physical_pair_loss w1.truth v1.truth (reportOf y) hg1
    have hsum := opposite_graphIndicator w0.truth.graph w1.truth.graph hg (reportOf y)
    have hAB : 2-2*a*graphIndicator w0.truth.graph (reportOf y) ≤ l0 y+l0' y := by
      dsimp [a,l0,l0',nativeReportLoss]
      nlinarith
    have hBB : 2-2*b*graphIndicator w1.truth.graph (reportOf y) ≤ l1 y+l1' y := by
      dsimp [b,l1,l1',nativeReportLoss]
      nlinarith
    have hA' := mul_le_mul_of_nonneg_left hAB hb.le
    have hB' := mul_le_mul_of_nonneg_left hBB ha.le
    dsimp [C]
    have hh : a*b*(graphIndicator w0.truth.graph (reportOf y)+graphIndicator w1.truth.graph (reportOf y))=a*b := by rw [hsum,mul_one]
    nlinarith [hh]
  have htree : ∀ k (t : NativePurePolicy k), C ≤
      b*(fullRisk p l0 k t+fullRisk p l0' k t)+a*(fullRisk p l1 k t+fullRisk p l1' k t) := by
    intro k
    induction k with
    | zero => intro t; exact hleaf t
    | succ k ih =>
      intro t
      have hq := nativeLabelMean_bounds w0 hz t.1
      have hA := mul_le_mul_of_nonneg_left (ih t.2.1) (sub_nonneg.mpr hq.2)
      have hB := mul_le_mul_of_nonneg_left (ih t.2.2) hq.1
      simp only [fullRisk]
      have hq' : 0 ≤ p t.1 ∧ p t.1 ≤ 1 := hq
      nlinarith
  obtain ⟨μ,hμ⟩ := hf
  let M : Measure (NativePurePolicy n) := μ
  have hI : ∀ w : World lam δ ζ u K, Integrable (nativeFullRisk w n) M := by
    intro w
    apply Integrable.of_bound (nativeFullRisk_continuous w n).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds w hlam hz n t).1]
    exact (nativeFullRisk_bounds w hlam hz n t).2
  have htree' : ∀ t : NativePurePolicy n, C ≤ b*(nativeFullRisk w0 n t+nativeFullRisk v0 n t)+
      a*(nativeFullRisk w1 n t+nativeFullRisk v1 n t) := by
    intro t
    unfold nativeFullRisk
    rw [h0,h1,h2]
    exact htree n t
  have hI0 : Integrable (fun t => nativeFullRisk w0 n t+nativeFullRisk v0 n t) M := (hI w0).add (hI v0)
  have hI1 : Integrable (fun t => nativeFullRisk w1 n t+nativeFullRisk v1 n t) M := (hI w1).add (hI v1)
  have hJ := (hI0.const_mul b).add (hI1.const_mul a)
  have h := integral_mono (integrable_const C) hJ htree'
  change (∫ _ : NativePurePolicy n,C ∂M) ≤ ∫ t : NativePurePolicy n,
    b*(nativeFullRisk w0 n t+nativeFullRisk v0 n t)+a*(nativeFullRisk w1 n t+nativeFullRisk v1 n t) ∂M at h
  rw [integral_add (hI0.const_mul b) (hI1.const_mul a),integral_const_mul,integral_const_mul,
    integral_add (hI w0) (hI v0),integral_add (hI w1) (hI v1)] at h
  have h' : C ≤ b*(nativeExpectedRisk w0 n μ+nativeExpectedRisk v0 n μ)+
      a*(nativeExpectedRisk w1 n μ+nativeExpectedRisk v1 n μ) := by simpa [M,nativeExpectedRisk] using h
  have hbound : C ≤ 2*(a+b)*ε := by
    have hA := mul_le_mul_of_nonneg_left (add_le_add (hμ w0) (hμ v0)) hb.le
    have hB := mul_le_mul_of_nonneg_left (add_le_add (hμ w1) (hμ v1)) ha.le
    linarith
  have he : 1-a*b/(a+b) ≤ ε := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply (le_div_iff₀ (show 0<a+b by linarith)).2
    dsimp [C] at hbound
    nlinarith
  have hden : a+b=2-diam3 w0.truth.theta v0.truth.theta/2-diam3 w1.truth.theta v1.truth.theta/2 := by dsimp [a,b]; ring
  rw [hden] at he
  exact he

#print axioms native_mixed_floor
end
end O35Formal
