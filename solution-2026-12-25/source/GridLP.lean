import GridBank
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem physical_report_transfer (m : Model) (y y' : Report) (d : ℝ) (hd : 0 ≤ d)
    (hg : y.graph=y'.graph) (hc : ∀ i,|y.theta i-y'.theta i|≤d) :
    physicalLoss m y' ≤ physicalLoss m y+d := by
  unfold physicalLoss
  rw [← hg]
  split
  · have h (i : Fin 3) : |m.theta i-y'.theta i| ≤ |m.theta i-y.theta i|+d := by
      calc
        _ = |(m.theta i-y.theta i)+(y.theta i-y'.theta i)| := by congr 1; ring
        _ ≤ |m.theta i-y.theta i|+|y.theta i-y'.theta i| := abs_add_le _ _
        _ ≤ _ := by linarith [hc i]
    apply max_le
    · exact (h 0).trans (by have hh : |m.theta 0-y.theta 0| ≤ max |m.theta 0-y.theta 0| (max |m.theta 1-y.theta 1| |m.theta 2-y.theta 2|) := le_max_left _ _; linarith)
    · apply max_le
      · exact (h 1).trans (by
          have hh : |m.theta 1-y.theta 1| ≤ max |m.theta 0-y.theta 0| (max |m.theta 1-y.theta 1| |m.theta 2-y.theta 2|) := (le_max_left _ _).trans (le_max_right _ _)
          linarith)
      · exact (h 2).trans (by
          have hh : |m.theta 2-y.theta 2| ≤ max |m.theta 0-y.theta 0| (max |m.theta 1-y.theta 1| |m.theta 2-y.theta 2|) := (le_max_right _ _).trans (le_max_right _ _)
          linarith)
  · linarith

theorem finite_report_net (d : ℝ) (hd : 0 < d) :
    ∃ R : Finset NativeReportSpace,∀ y : NativeReportSpace,∃ y' ∈ R,y.1=y'.1 ∧
      ∀ i, |(y.2 i:ℝ)-(y'.2 i:ℝ)|≤d := by
  classical
  let A := Fin 3 → Icc (0:ℝ) 1
  have ht : TotallyBounded (range (id : A→A)) :=
    (isCompact_univ : IsCompact (univ : Set A)).totallyBounded.subset (subset_univ _)
  obtain ⟨T,hT⟩ := finite_actual_net (id : A→A) ht d hd
  refine ⟨Finset.univ ×ˢ T,?_⟩
  intro y
  obtain ⟨x,hx,hx'⟩ := hT y.2
  refine ⟨(y.1,x),Finset.mem_product.2 ⟨Finset.mem_univ _,hx⟩,rfl,?_⟩
  intro i
  exact ((dist_pi_lt_iff hd).1 hx' i).le

def roundFull {Q Y : Type} (r : Y → Y) : (n : ℕ) → FullTree Q Y n → FullTree Q Y n
  | 0,y => r y
  | n+1,t => (t.1,roundFull r n t.2.1,roundFull r n t.2.2)

def gridTreeSet (S : Finset NativeLabel) (R : Finset NativeReportSpace) : (n : ℕ) → Set (NativePurePolicy n)
  | 0 => (show Set (NativePurePolicy 0) from (↑R : Set NativeReportSpace))
  | n+1 => (↑S : Set NativeLabel) ×ˢ (gridTreeSet S R n ×ˢ gridTreeSet S R n)

theorem gridTreeSet_finite (S : Finset NativeLabel) (R : Finset NativeReportSpace) :
    ∀ n,(gridTreeSet S R n).Finite := by
  intro n
  induction n with
  | zero => change (↑R : Set NativeReportSpace).Finite; exact R.finite_toSet
  | succ n ih => exact S.finite_toSet.prod (ih.prod ih)

theorem roundFull_mem (S : Finset NativeLabel) (R : Finset NativeReportSpace)
    (r : NativeReportSpace → NativeReportSpace) (hr : ∀ y,r y ∈ R) :
    ∀ n (t : NativePurePolicy n),t ∈ treesWithin (↑S : Set NativeLabel) n →
      roundFull r n t ∈ gridTreeSet S R n := by
  intro n
  induction n with
  | zero => intro t _; change r t ∈ R; exact hr t
  | succ n ih =>
    intro t ht
    exact ⟨ht.1,ih _ ht.2.1,ih _ ht.2.2⟩

theorem gridTreeSet_within (S : Finset NativeLabel) (R : Finset NativeReportSpace) :
    ∀ n,gridTreeSet S R n ⊆ treesWithin (↑S : Set NativeLabel) n := by
  intro n
  induction n with
  | zero => exact subset_univ _
  | succ n ih =>
    intro t ht
    exact ⟨ht.1,ih ht.2.1,ih ht.2.2⟩

theorem roundFull_risk {Q Y : Type} (p : Q → ℝ) (l : Y → ℝ) (r : Y→Y) (d : ℝ)
    (hp : ∀ q,0≤p q ∧ p q≤1) (hr : ∀ y,l (r y)≤l y+d) :
    ∀ n (t : FullTree Q Y n),fullRisk p l n (roundFull r n t) ≤ fullRisk p l n t+d := by
  intro n
  induction n with
  | zero => intro t; exact hr t
  | succ n ih =>
    intro t
    have h0 := mul_le_mul_of_nonneg_left (ih t.2.1) (sub_nonneg.mpr (hp t.1).2)
    have h1 := mul_le_mul_of_nonneg_left (ih t.2.2) (hp t.1).1
    simp only [roundFull,fullRisk]
    nlinarith

/-- A finite LP on fully rounded pure trees: its entire column set is finite.
The restriction is only an approximation for the terminal report coordinates;
the original graph and physical MAX loss are retained. -/
def gridLPFeasible {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) (R : Finset NativeReportSpace)
    (ε : ℝ) (n : ℕ) : Prop :=
  ∃ A : Finset (NativePurePolicy n), (∀ t ∈ A,t ∈ gridTreeSet S R n) ∧
    ∃ a : NativePurePolicy n → ℝ, (∀ t ∈ A,0≤a t) ∧ (∑ t ∈ A,a t)=1 ∧
     ∀ w ∈ G,(∑ t ∈ A,a t*nativeFullRisk w n t)≤ε

theorem gridLP_sound {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) (R : Finset NativeReportSpace)
    (ε : ℝ) (n : ℕ) (h : gridLPFeasible S G R ε n) : gridFeasible S G ε n := by
  obtain ⟨A,hA,a,ha,hs,hR⟩ := h
  refine ⟨finiteLaw A a ha hs,?_,?_⟩
  · rw [ae_iff]
    have hmeas : MeasurableSet {t : NativePurePolicy n | ¬t ∈ treesWithin (↑S : Set NativeLabel) n} :=
      (treesWithin_compact (Q:=NativeLabel) (Y:=NativeReportSpace) (↑S) S.finite_toSet.isCompact n).isClosed.measurableSet.compl
    change (∑ t ∈ A, ENNReal.ofReal (a t) • Measure.dirac t) {t | ¬t ∈ treesWithin (↑S : Set NativeLabel) n}=0
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Measure.smul_apply,Measure.dirac_apply' _ hmeas]
    have hmem : t ∉ {t : NativePurePolicy n | ¬t ∈ treesWithin (↑S : Set NativeLabel) n} := by
      exact not_not_intro (gridTreeSet_within S R n (hA t ht))
    simp [Set.indicator_of_notMem hmem]
  · intro w hw
    unfold nativeExpectedRisk
    rw [finiteLaw_integral]
    exact hR w hw

theorem gridLP_complete_approx {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0≤lam) (hz : 0≤ζ ∧ ζ<1/2)
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K))
    (d : ℝ) (hd : 0<d) (R : Finset NativeReportSpace)
    (hR : ∀ y : NativeReportSpace,∃ y' ∈ R,y.1=y'.1 ∧ ∀ i,|(y.2 i:ℝ)-(y'.2 i:ℝ)|≤d)
    (ε : ℝ) (n : ℕ) (hf : gridFeasible S G ε n) :
    gridLPFeasible S G R (ε+2*d) n := by
  classical
  choose r hrmem hrgraph hrcoord using hR
  obtain ⟨μ,hwithin,hμ⟩ := hf
  let T := {t : NativePurePolicy n // t ∈ gridTreeSet S R n}
  let C := fun (t : T) (w : ↥G) => nativeFullRisk w.val n t.val
  have hBayes : ∀ z : ↥G→ℝ, (∀ i,0≤z i) → ∀ e : ℝ,0<e →
      ∃ t : T,(∑ w,z w*C t w)≤(∑ w,z w*(ε+d))+e := by
    intro z hz0 e he
    let C0 := fun t : NativePurePolicy n => ∑ w : ↥G,z w*nativeFullRisk w.val n t
    let M : Measure (NativePurePolicy n) := μ
    have hI : ∀ w : ↥G, Integrable (nativeFullRisk w.val n) M := by
      intro w
      apply Integrable.of_bound (nativeFullRisk_continuous w.val n).aestronglyMeasurable 1
      filter_upwards with t
      rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds w.val hlam hz n t).1]
      exact (nativeFullRisk_bounds w.val hlam hz n t).2
    have hC0 : Integrable C0 M := integrable_finsetSum _ (fun w _ => (hI w).const_mul (z w))
    have hAvg : ∫ t,C0 t ∂M ≤ ∑ w,z w*ε := by
      unfold C0
      rw [integral_finsetSum _ (fun w _ => (hI w).const_mul (z w))]
      apply Finset.sum_le_sum
      intro w _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hμ w.val w.property) (hz0 w)
    have hex : ∃ t : NativePurePolicy n,t∈treesWithin (↑S : Set NativeLabel) n ∧
        C0 t ≤ (∑ w,z w*ε)+e := by
      by_contra! h
      have hAE : ∀ᵐ t ∂M, (∑ w,z w*ε)+e ≤ C0 t := hwithin.mono (fun t ht => (h t ht).le)
      have hh := integral_mono_ae (integrable_const ((∑ w,z w*ε)+e)) hC0 hAE
      have hh' : (∑ w,z w*ε)+e ≤ ∫ t,C0 t ∂M := by simpa [M] using hh
      linarith
    obtain ⟨t,ht,hCt⟩ := hex
    let t' : T := ⟨roundFull r n t,roundFull_mem S R r hrmem n t ht⟩
    refine ⟨t',?_⟩
    have hround (w : ↥G) : C t' w ≤ nativeFullRisk w.val n t+d :=
      roundFull_risk (nativeLabelMean w.val) (nativeReportLoss w.val.truth) r d
        (nativeLabelMean_bounds w.val hz) (fun y => physical_report_transfer _ _ _ d hd.le
          (by exact congrArg graphOfBit (hrgraph y)) (hrcoord y)) n t
    calc
      _ ≤ ∑ w,z w*(nativeFullRisk w.val n t+d) :=
        Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hround w) (hz0 w))
      _ = C0 t+∑ w,z w*d := by simp_rw [mul_add]; rw [Finset.sum_add_distrib]
      _ ≤ (∑ w,z w*(ε+d))+e := by
        simp_rw [mul_add,Finset.sum_add_distrib]
        linarith
  obtain ⟨A,a,ha,hs,hA⟩ := finite_prior_separation C (fun _ => ε+d) hBayes d hd
  let emb : T ↪ NativePurePolicy n := ⟨Subtype.val,Subtype.val_injective⟩
  let a' := fun t : NativePurePolicy n => if h : t∈gridTreeSet S R n then a (⟨t,h⟩ : T) else 0
  refine ⟨A.map emb,?_,a',?_,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.1 ht
    exact v.property
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.1 ht
    simpa [a',emb,v.property] using ha v hv
  · rw [Finset.sum_map]
    simpa [a',emb] using hs
  · intro w hw
    rw [Finset.sum_map]
    have hh := hA (⟨w,hw⟩ : ↥G)
    simpa [a',emb,C,two_mul,add_assoc] using hh

#print axioms physical_report_transfer
#print axioms finite_report_net
#print axioms gridTreeSet_finite
#print axioms roundFull_risk
#print axioms gridLP_sound
#print axioms gridLP_complete_approx
end
end O35Formal
namespace O35Formal
noncomputable section
/-- Public fixed finite linear program (rounded pure-tree columns) with any
prescribed additive accuracy, in both directions, at the original cap.
This is independently sufficient for finite evaluation without relying
on the exact compact-report sequence-form LP. -/
theorem native_finite_LP_accuracy (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0≤lam) (hδ : 0<δ) (hz : 0≤ζ ∧ ζ<1/2) (hu : utilityAdmissible lam u)
    (n : ℕ) (s : ℝ) (hs : 0<s) :
    ∃ S : Finset NativeLabel,∃ G : Finset (World lam δ ζ u K),∃ R : Finset NativeReportSpace,
      ∀ ε : ℝ,
        (nativeFeasible lam δ ζ u K ε n → gridLPFeasible S G R (ε+s) n) ∧
        (gridLPFeasible S G R ε n → nativeFeasible lam δ ζ u K (ε+s) n) := by
  obtain ⟨S,G,hG⟩ := native_finite_grid_accuracy lam δ ζ u K hlam hδ hz hu n (s/2) (by positivity)
  obtain ⟨R,hR⟩ := finite_report_net (s/4) (by positivity)
  refine ⟨S,G,R,fun ε => ⟨?_,?_⟩⟩
  · intro hf
    have hh := gridLP_complete_approx hlam hz S G (s/4) (by positivity) R hR (ε+s/2) n ((hG ε).1 hf)
    convert hh using 1 <;> ring
  · intro hf
    obtain ⟨μ,hμ⟩ := (hG ε).2 (gridLP_sound S G R ε n hf)
    exact ⟨μ,fun w => by linarith [hμ w]⟩

#print axioms native_finite_LP_accuracy
end
end O35Formal

