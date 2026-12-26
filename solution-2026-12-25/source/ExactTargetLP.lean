import StrictTarget
open Set Finset MeasureTheory Topology
namespace O35Formal
noncomputable section

def extendFullOne {Q Y : Type} (idle : Q) : (n : ℕ) → FullTree Q Y n → FullTree Q Y (n+1)
  | 0,t => (idle,t,t)
  | n+1,t => (t.1,extendFullOne idle n t.2.1,extendFullOne idle n t.2.2)

theorem extendFullOne_continuous {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y]
    (idle : Q) : ∀ n, Continuous (extendFullOne (Y:=Y) idle n) := by
  intro n
  induction n with
  | zero =>
    change Continuous (fun t : Y => (idle,t,t))
    exact continuous_const.prodMk (continuous_id.prodMk continuous_id)
  | succ n ih =>
    change Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) =>
      (t.1,extendFullOne idle n t.2.1,extendFullOne idle n t.2.2))
    exact continuous_fst.prodMk ((ih.comp (continuous_fst.comp continuous_snd)).prodMk
      (ih.comp (continuous_snd.comp continuous_snd)))

theorem extendFullOne_risk {Q Y : Type} (idle : Q) (p : Q → ℝ) (l : Y → ℝ) :
    ∀ n (t : FullTree Q Y n), fullRisk p l (n+1) (extendFullOne idle n t)=fullRisk p l n t := by
  intro n
  induction n with
  | zero => intro t; simp only [extendFullOne,fullRisk]; ring
  | succ n ih =>
    intro t
    change (1-p t.1)*fullRisk p l (n+1) (extendFullOne idle n t.2.1)+
      p t.1*fullRisk p l (n+1) (extendFullOne idle n t.2.2)=_
    rw [ih,ih]
    rfl

theorem native_feasible_cap_succ {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {ε : ℝ} {n : ℕ}
    (hf : nativeFeasible lam δ ζ u K ε n) : nativeFeasible lam δ ζ u K ε (n+1) := by
  obtain ⟨μ,hμ⟩ := hf
  let f := extendFullOne (Y:=NativeReportSpace) (none : NativeLabel) n
  have hm : Measurable f := (extendFullOne_continuous (Y:=NativeReportSpace) (none : NativeLabel) n).measurable
  refine ⟨μ.map hm.aemeasurable,?_⟩
  intro w
  unfold nativeExpectedRisk
  rw [ProbabilityMeasure.toMeasure_map,integral_map hm.aemeasurable (nativeFullRisk_continuous w (n+1)).aestronglyMeasurable]
  change (∫ t,nativeFullRisk w (n+1) (f t) ∂(μ : Measure (NativePurePolicy n)))≤ε
  have heq (t : NativePurePolicy n) : nativeFullRisk w (n+1) (f t)=nativeFullRisk w n t :=
    extendFullOne_risk (none : NativeLabel) (nativeLabelMean w) (nativeReportLoss w.truth) n t
  simp_rw [heq]
  exact hμ w

theorem native_feasible_cap_mono {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {ε : ℝ} {n m : ℕ}
    (h : n≤m) (hf : nativeFeasible lam δ ζ u K ε n) : nativeFeasible lam δ ζ u K ε m := by
  induction m,h using Nat.le_induction with
  | base => exact hf
  | succ m hm ih => exact native_feasible_cap_succ ih

/-- An exact-target finite LP test, with no strict slack in the desired
O35 target. A successful finite test is sound for all worlds at cap 3n;
a feasible n-read native policy guarantees that this test succeeds. -/
theorem native_exact_target_finite_test (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0≤lam) (hδ : 0<δ) (hz : 0<ζ ∧ ζ<1/2) (hu : utilityAdmissible lam u)
    (D ε : ℝ) (hD : 0<D) (he : ε≤D/32)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : D≤nativeModelDistance m0 m1) (n : ℕ) :
    ∃ S : Finset NativeLabel,∃ G : Finset (World lam δ ζ u K),∃ R : Finset NativeReportSpace,
      let s := D*(ζ/(1-ζ))^n/512
      (nativeFeasible lam δ ζ u K ε n → gridLPFeasible S G R (ε-s) (3*n)) ∧
      (gridLPFeasible S G R (ε-s) (3*n) → nativeFeasible lam δ ζ u K ε (3*n)) := by
  let s := D*(ζ/(1-ζ))^n/512
  have hp : 0<ζ/(1-ζ) := div_pos hz.1 (by linarith [hz.2])
  have hs : 0<s := by dsimp [s]; positivity
  have hh : n+n+n=3*n := by omega
  obtain ⟨S,G,R,hLP⟩ := native_finite_LP_accuracy lam δ ζ u K hlam hδ ⟨hz.1.le,hz.2⟩ hu (3*n) s hs
  refine ⟨S,G,R,?_⟩
  change (nativeFeasible lam δ ζ u K ε n → gridLPFeasible S G R (ε-s) (3*n)) ∧
    (gridLPFeasible S G R (ε-s) (3*n) → nativeFeasible lam δ ζ u K ε (3*n))
  constructor
  · intro hf
    have h' := native_strict_target_improvement lam δ ζ u K hlam hδ hz hu n D ε hD he
      m0 m1 hm0 hm1 hsep hf
    rw [hh] at h'
    have h'' : nativeFeasible lam δ ζ u K (ε-2*s) (3*n) := by
      obtain ⟨μ,hμ⟩ := h'
      refine ⟨μ,fun w => ?_⟩
      have h := hμ w
      dsimp [s] at *
      linarith
    have hTest := (hLP (ε-2*s)).1 h''
    have heq : ε-2*s+s=ε-s := by ring
    rwa [heq] at hTest
  · intro hg
    have h' := (hLP (ε-s)).2 hg
    have heq : ε-s+s=ε := by ring
    rwa [heq] at h'

#print axioms native_feasible_cap_mono
#print axioms native_exact_target_finite_test
end
end O35Formal

