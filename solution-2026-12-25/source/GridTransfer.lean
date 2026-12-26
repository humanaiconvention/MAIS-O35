import FloorTransition
open Set MeasureTheory Topology Filter
namespace O35Formal
noncomputable section

def relabelFull {Q Y : Type} (j : Q → Q) : (n : ℕ) → FullTree Q Y n → FullTree Q Y n
  | 0,y => y
  | n+1,t => (j t.1,relabelFull j n t.2.1,relabelFull j n t.2.2)

theorem relabelFull_continuous {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y]
    (j : Q → Q) (hj : Continuous j) : ∀ n, Continuous (relabelFull (Y:=Y) j n) := by
  intro n
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    change Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) =>
      (j t.1,relabelFull j n t.2.1,relabelFull j n t.2.2))
    exact (hj.comp continuous_fst).prodMk ((ih.comp (continuous_fst.comp continuous_snd)).prodMk
      (ih.comp (continuous_snd.comp continuous_snd)))

theorem relabelFull_risk {Q Y : Type} (j : Q → Q) (p : Q → ℝ) (l : Y → ℝ) :
    ∀ n (t : FullTree Q Y n), fullRisk p l n (relabelFull j n t)=fullRisk (fun q => p (j q)) l n t := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t; simp [relabelFull,fullRisk,ih]

theorem relabelFull_within {Q Y : Type} (j : Q → Q) (G : Set Q) (hj : ∀ q,j q ∈ G) :
    ∀ n (t : FullTree Q Y n), relabelFull j n t ∈ treesWithin G n := by
  intro n
  induction n with
  | zero => intro t; trivial
  | succ n ih =>
    intro t
    exact ⟨hj _,ih _,ih _⟩

theorem fullRisk_eq_within {Q Y : Type} (p p' : Q → ℝ) (l : Y → ℝ)
    (S : Set Q) (hp : ∀ q ∈ S,p q=p' q) :
    ∀ n (t : FullTree Q Y n), t ∈ treesWithin S n →
      fullRisk p l n t = fullRisk p' l n t := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t ht
    simp only [fullRisk,hp _ ht.1,ih _ ht.2.1,ih _ ht.2.2]

def gridFeasible {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ μ : NativePolicy n, (∀ᵐ t ∂(μ : Measure (NativePurePolicy n)), t ∈ treesWithin (↑S : Set NativeLabel) n) ∧
    ∀ w ∈ G,nativeExpectedRisk w n μ ≤ ε

theorem nativeRelabelPolicy_transfer {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (j : NativeLabel → NativeLabel)
    (w : World lam δ ζ u K) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hd : ∀ q,|nativeLabelMean w (j q)-nativeLabelMean w q| ≤ ρ) (n : ℕ)
    (μ : NativePolicy n) :
    nativeExpectedRisk w n (μ.map ((relabelFull_continuous (Y:=NativeReportSpace) j continuous_of_discreteTopology n).measurable.aemeasurable)) ≤
      nativeExpectedRisk w n μ+(n:ℝ)*ρ := by
  let M : Measure (NativePurePolicy n) := μ
  let f := relabelFull (Y:=NativeReportSpace) j n
  have hfm : Measurable f := (relabelFull_continuous j continuous_of_discreteTopology n).measurable
  have hcont := nativeFullRisk_continuous w n
  have hA : Integrable (fun t => nativeFullRisk w n (f t)) M := by
    apply Integrable.of_bound (hcont.comp (relabelFull_continuous j continuous_of_discreteTopology n)).aestronglyMeasurable 1
    filter_upwards with t
    change ‖nativeFullRisk w n (f t)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds w hlam hz n (f t)).1]
    exact (nativeFullRisk_bounds w hlam hz n (f t)).2
  have hB : Integrable (nativeFullRisk w n) M := by
    apply Integrable.of_bound hcont.aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds w hlam hz n t).1]
    exact (nativeFullRisk_bounds w hlam hz n t).2
  have hpoint : ∀ t : NativePurePolicy n, nativeFullRisk w n (f t) ≤ nativeFullRisk w n t+(n:ℝ)*ρ := by
    intro t
    unfold nativeFullRisk f
    rw [relabelFull_risk,fullRisk_eq_tree,fullRisk_eq_tree]
    have h := risk_transfer_upper (fun q => nativeLabelMean w (j q)) (nativeLabelMean w)
      (nativeReportLoss w.truth) (nativeReportLoss w.truth) ρ 0 hρ
      (fun q => nativeLabelMean_bounds w hz (j q)) (nativeLabelMean_bounds w hz)
      (fun y => ⟨physicalLoss_nonneg w.truth (reportOf y),physicalLoss_le_one w.truth (reportOf y)
        (admissible_truth lam w.truth hlam w.margin)⟩) hd (fun y => by linarith) (fullToTree n t)
    simpa [fullToTree_depth] using h
  have h := integral_mono hA (hB.add (integrable_const ((n:ℝ)*ρ))) hpoint
  change (∫ t, nativeFullRisk w n (f t) ∂M) ≤ ∫ t, nativeFullRisk w n t+(n:ℝ)*ρ ∂M at h
  rw [integral_add hB (integrable_const ((n:ℝ)*ρ))] at h
  unfold nativeExpectedRisk
  rw [ProbabilityMeasure.toMeasure_map,integral_map hfm.aemeasurable hcont.aestronglyMeasurable]
  simpa [M,f] using h

/-- The finite bank is a lower comparison: relabel an arbitrary original
adaptive policy, retaining its private tree and branch memory. -/
theorem native_grid_lower {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (S : Finset NativeLabel)
    (G : Finset (World lam δ ζ u K)) (j : NativeLabel → NativeLabel) (hj : ∀ q,j q ∈ S)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hd : ∀ w ∈ G,∀ q,|nativeLabelMean w (j q)-nativeLabelMean w q| ≤ ρ)
    (ε : ℝ) (n : ℕ) (hf : nativeFeasible lam δ ζ u K ε n) :
    gridFeasible S G (ε+(n:ℝ)*ρ) n := by
  obtain ⟨μ,hμ⟩ := hf
  let f := relabelFull (Y:=NativeReportSpace) j n
  have hfm : Measurable f := (relabelFull_continuous j continuous_of_discreteTopology n).measurable
  refine ⟨μ.map hfm.aemeasurable,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hfm.aemeasurable ?_).2
    · exact Filter.Eventually.of_forall (relabelFull_within (Y:=NativeReportSpace) j (↑S) hj n)
    · exact (treesWithin_compact (Q:=NativeLabel) (Y:=NativeReportSpace) (↑S : Set NativeLabel) S.finite_toSet.isCompact n).isClosed.measurableSet
  · intro w hw
    have h := nativeRelabelPolicy_transfer hlam hz j w ρ hρ (hd w hw) n μ
    linarith [hμ w]

theorem native_grid_risk_transfer {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (S : Finset NativeLabel)
    (w w' : World lam δ ζ u K) (η ρ : ℝ) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hg : w.truth.graph=w'.truth.graph) (htheta : ∀ i,|w.truth.theta i-w'.truth.theta i| ≤ η)
    (hp : ∀ q ∈ S,|nativeLabelMean w q-nativeLabelMean w' q| ≤ ρ)
    (n : ℕ) (μ : NativePolicy n)
    (hwithin : ∀ᵐ t ∂(μ : Measure (NativePurePolicy n)),t ∈ treesWithin (↑S : Set NativeLabel) n) :
    nativeExpectedRisk w n μ ≤ nativeExpectedRisk w' n μ+η+(n:ℝ)*ρ := by
  classical
  let p := fun q : NativeLabel => if q ∈ S then nativeLabelMean w' q else nativeLabelMean w q
  have hp' : ∀ q,0 ≤ p q ∧ p q ≤ 1 := by
    intro q; unfold p; split
    · exact nativeLabelMean_bounds w' hz q
    · exact nativeLabelMean_bounds w hz q
  have hpρ : ∀ q,|nativeLabelMean w q-p q|≤ρ := by
    intro q; unfold p; split
    · exact hp q (by assumption)
    · simpa using hρ
  have hpoint : ∀ t : NativePurePolicy n,t ∈ treesWithin (↑S : Set NativeLabel) n →
      nativeFullRisk w n t ≤ nativeFullRisk w' n t+η+(n:ℝ)*ρ := by
    intro t ht
    unfold nativeFullRisk
    have heq := fullRisk_eq_within p (nativeLabelMean w') (nativeReportLoss w'.truth) (↑S)
      (fun q hq => by simp [p,show q∈S from hq]) n t ht
    rw [← heq,fullRisk_eq_tree,fullRisk_eq_tree]
    have h := risk_transfer_upper (nativeLabelMean w) p (nativeReportLoss w.truth)
      (nativeReportLoss w'.truth) ρ η hρ (nativeLabelMean_bounds w hz) hp'
      (fun y => ⟨physicalLoss_nonneg w'.truth (reportOf y),physicalLoss_le_one w'.truth (reportOf y)
        (admissible_truth lam w'.truth hlam w'.margin)⟩) hpρ
      (fun y => physicalLoss_transfer _ _ _ η hg hη htheta) (fullToTree n t)
    simpa [fullToTree_depth] using h
  let M : Measure (NativePurePolicy n) := μ
  have hI : ∀ v : World lam δ ζ u K, Integrable (nativeFullRisk v n) M := by
    intro v
    apply Integrable.of_bound (nativeFullRisk_continuous v n).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds v hlam hz n t).1]
    exact (nativeFullRisk_bounds v hlam hz n t).2
  have h := integral_mono_ae (hI w) (((hI w').add (integrable_const η)).add (integrable_const ((n:ℝ)*ρ)))
    (hwithin.mono hpoint)
  change (∫ t, nativeFullRisk w n t ∂M) ≤ ∫ t,nativeFullRisk w' n t+η+(n:ℝ)*ρ ∂M at h
  have hIη : Integrable (fun t => nativeFullRisk w' n t+η) M := (hI w').add (integrable_const η)
  rw [integral_add hIη (integrable_const ((n:ℝ)*ρ)),
    integral_add (hI w') (integrable_const η)] at h
  simpa [M,nativeExpectedRisk] using h

theorem native_grid_upper {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (S : Finset NativeLabel)
    (G : Finset (World lam δ ζ u K)) (η ρ : ℝ) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hcover : ∀ w : World lam δ ζ u K,∃ w' ∈ G,w.truth.graph=w'.truth.graph ∧
      (∀ i,|w.truth.theta i-w'.truth.theta i|≤η) ∧
      ∀ q ∈ S,|nativeLabelMean w q-nativeLabelMean w' q|≤ρ)
    (ε : ℝ) (n : ℕ) (hf : gridFeasible S G ε n) :
    nativeFeasible lam δ ζ u K (ε+η+(n:ℝ)*ρ) n := by
  obtain ⟨μ,hwithin,hμ⟩ := hf
  refine ⟨μ,?_⟩
  intro w
  obtain ⟨w',hw',hg,htheta,hp⟩ := hcover w
  have h := native_grid_risk_transfer hlam hz S w w' η ρ hη hρ hg htheta hp n μ hwithin
  linarith [hμ w' hw']

#print axioms relabelFull_continuous
#print axioms relabelFull_risk
#print axioms relabelFull_within
#print axioms fullRisk_eq_within
#print axioms nativeRelabelPolicy_transfer
#print axioms native_grid_lower
#print axioms native_grid_risk_transfer
#print axioms native_grid_upper
end
end O35Formal
