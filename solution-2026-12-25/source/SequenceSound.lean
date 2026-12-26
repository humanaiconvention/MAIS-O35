import SequenceBayes
open Set Finset MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace O35Formal
noncomputable section

theorem native_sequence_sound {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) (hS : S.Nonempty)
    (hlam : 0≤lam) (hz : 0≤ζ ∧ ζ<1/2) (n : ℕ) (ε : ℝ) (r : ↥G → ℝ)
    (hr : ∀ i,r i≤ε) (h : nativeSequenceFeas S G n 1 r) : gridFeasible S G ε n := by
  classical
  let C := treesWithin (Y:=NativeReportSpace) (↑S : Set NativeLabel) n
  let T := {t : NativePurePolicy n // t ∈ C}
  let R : T → ↥G → ℝ := fun t i => nativeFullRisk i.val n t.val
  have hBayes : ∀ z : ↥G → ℝ,(∀ i,0≤z i) → ∀ e : ℝ,0<e →
      ∃ t : T,(∑ i,z i*R t i)≤(∑ i,z i*r i)+e := by
    intro z hz0 e he
    obtain ⟨t,ht,hR⟩ := native_sequence_Bayes S G hS hlam hz n 1 r z hz0 h
    refine ⟨⟨t,ht⟩,?_⟩
    change (∑ i,z i*nativeFullRisk i.val n t)≤(∑ i,z i*r i)+e
    have hh : (∑ i,z i*nativeFullRisk i.val n t)≤∑ i,z i*r i := by simpa only [one_mul] using hR
    exact hh.trans (le_add_of_nonneg_right he.le)
  have hcomp : IsCompact C := treesWithin_compact _ S.finite_toSet.isCompact n
  have hfin : ∀ W : Finset ↥G,∀ e : ℝ,0<e → ∃ μ : NativePolicy n,
      (∀ j : ℕ,μ (Cᶜ)≤(0:ℝ≥0)) ∧
      ∀ i∈W,(∫ t,nativeRiskBCF i.val hlam hz n t ∂(μ : Measure (NativePurePolicy n)))≤r i+e := by
    intro W e he
    obtain ⟨A,a,ha,hs,hA⟩ := finite_prior_separation R r hBayes e he
    let μ := indexedLaw A a (fun t : T => t.val) ha hs
    refine ⟨μ,?_ ,?_⟩
    · intro j
      have hmeas : MeasurableSet Cᶜ := hcomp.isClosed.measurableSet.compl
      have hzero : (μ : Measure (NativePurePolicy n)) Cᶜ=0 := by
        change (∑ t∈A, ENNReal.ofReal (a t) • Measure.dirac t.val) Cᶜ=0
        rw [Measure.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro t ht
        rw [Measure.smul_apply,Measure.dirac_apply' _ hmeas]
        have htc : t.val∉Cᶜ := by simpa using t.property
        simp [Set.indicator_of_notMem htc]
      rw [ProbabilityMeasure.coeFn_def]
      change ((μ : Measure (NativePurePolicy n)) Cᶜ).toNNReal≤0
      simp [hzero]
    · intro i hi
      change (∫ t,nativeFullRisk i.val n t ∂(μ : Measure (NativePurePolicy n)))≤r i+e
      rw [indexedLaw_integral]
      exact hA i
  obtain ⟨μ,hμ,hR⟩ := compact_probability_fip (fun _ : ℕ => C) (fun _ : ℕ => (0:ℝ≥0))
    tendsto_const_nhds (fun _ => hcomp) (fun _ _ _ => subset_rfl)
    (fun i : ↥G => nativeRiskBCF i.val hlam hz n) r hfin
  refine ⟨μ,?_ ,?_⟩
  · rw [ae_iff]
    change (μ : Measure (NativePurePolicy n)) Cᶜ=0
    have hh := hμ 0
    rw [ProbabilityMeasure.coeFn_def] at hh
    have ht : (μ : Measure (NativePurePolicy n)) Cᶜ ≠ ∞ := measure_ne_top _ _
    have heq : ((μ : Measure (NativePurePolicy n)) Cᶜ).toNNReal=0 := le_antisymm hh zero_le
    have he := congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞)) heq
    simpa [ENNReal.coe_toNNReal ht] using he
  · intro w hw
    exact (hR (⟨w,hw⟩ : ↥G)).trans (hr ⟨w,hw⟩)

#print axioms native_sequence_sound
end
end O35Formal

