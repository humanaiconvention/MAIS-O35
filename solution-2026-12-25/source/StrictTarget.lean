import RescueGain
import TripleCompose
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem finiteReportStat_triple_realization {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {n : ℕ}
    (A : Finset (NativePurePolicy n)) (a : NativePurePolicy n → ℝ)
    (ha : ∀ t∈A,0≤a t) (hs : ∑ t∈A,a t=1)
    (selector : Bool → NativeReportSpace → NativeReportSpace → NativeReportSpace → NativeReportSpace) :
    ∃ μ : NativePolicy (n+n+n), ∀ w : World lam δ ζ u K,
      nativeExpectedRisk w (n+n+n) μ =
        finiteReportStat A a w (fun y => finiteReportStat A a w (fun z =>
          (finiteReportStat A a w (fun v => nativeReportLoss w.truth (selector true y z v))+
            finiteReportStat A a w (fun v => nativeReportLoss w.truth (selector false y z v)))/2)) := by
  classical
  let S := A ×ˢ (A ×ˢ (A ×ˢ (Finset.univ : Finset Bool)))
  let wt : NativePurePolicy n × (NativePurePolicy n × (NativePurePolicy n × Bool)) → ℝ :=
    fun i => a i.1*(a i.2.1*(a i.2.2.1*(1/2)))
  let tr := fun (i : NativePurePolicy n × (NativePurePolicy n × (NativePurePolicy n × Bool))) =>
    tripleFullTree n i.1 i.2.1 i.2.2.1 (selector i.2.2.2)
  have hwt : ∀ i∈S,0≤wt i := by
    intro i hi
    have h := Finset.mem_product.mp hi
    have h' := Finset.mem_product.mp h.2
    have h'' := Finset.mem_product.mp h'.2
    dsimp [wt]
    exact mul_nonneg (ha i.1 h.1) (mul_nonneg (ha i.2.1 h'.1) (mul_nonneg (ha i.2.2.1 h''.1) (by norm_num)))
  have hsum : ∑ i∈S,wt i=1 := by
    dsimp [S,wt]
    simp only [Finset.sum_product,Finset.sum_insert,Finset.sum_singleton,Finset.mem_singleton,Bool.true_eq_false,not_false_eq_true]
    simp_rw [show ∀ x y z : ℝ,x*(y*(z*(1/2)))+x*(y*(z*(1/2)))=x*(y*z) by intros; ring]
    simp_rw [←Finset.mul_sum,hs,mul_one]
    simp [hs]
  refine ⟨indexedLaw S wt tr hwt hsum,?_⟩
  intro w
  unfold nativeExpectedRisk
  rw [indexedLaw_integral S wt tr _ hwt hsum]
  dsimp [S,wt,tr]
  simp only [Finset.sum_product, Finset.sum_insert,Finset.sum_singleton,Finset.mem_singleton,Bool.true_eq_false,not_false_eq_true,nativeFullRisk,tripleFullRisk]
  let p := nativeLabelMean w
  let l := nativeReportLoss w.truth
  let E := finiteReportStat A a w
  have hex (y z : NativeReportSpace) :
      (E (fun v => l (selector true y z v))+E (fun v => l (selector false y z v)))/2 =
        ∑ t∈A,a t*(1/2*(fullRisk p (fun v => l (selector false y z v)) n t+
          fullRisk p (fun v => l (selector true y z v)) n t)) := by
    dsimp [E,finiteReportStat,p,l]
    rw [←Finset.sum_add_distrib]
    simp_rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  change _ = E (fun y => E (fun z => (E (fun v => l (selector true y z v)) +
    E (fun v => l (selector false y z v)))/2))
  simp_rw [hex]
  unfold E finiteReportStat
  simp only [fullRisk_sum_rescue,fullRisk_mul',fullRisk_add']
  -- Expand product sums on the right, then compare the exact coefficients.
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem native_strict_target_improvement (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0≤lam) (hδ : 0<δ) (hz : 0<ζ ∧ ζ<1/2) (hu : utilityAdmissible lam u)
    (n : ℕ) (D ε : ℝ) (hD : 0<D) (he : ε≤D/32)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : D≤nativeModelDistance m0 m1) (hf : nativeFeasible lam δ ζ u K ε n) :
    nativeFeasible lam δ ζ u K (ε-D*(ζ/(1-ζ))^n/128) (n+n+n) := by
  let p := (ζ/(1-ζ))^n
  have hp0 : 0<p := pow_pos (div_pos hz.1 (by linarith [hz.2])) _
  have hp1 : p≤1 := pow_le_one₀ (div_nonneg hz.1.le (by linarith [hz.2]))
    ((div_le_one (by linarith [hz.2] : 0<1-ζ)).2 (by linarith [hz.2]))
  let s := D*p/512
  have hs : 0<s := by dsimp [s]; positivity
  obtain ⟨A,a,ha,ha1,hA⟩ := native_finite_support_approx lam δ ζ u K hlam hδ ⟨hz.1.le,hz.2⟩ hu n ε s hs hf
  have hr (w : World lam δ ζ u K) : finiteReportStat A a w (nativeReportLoss w.truth)≤ε+s := hA w
  have he' : ε+s≤D/16 := by
    dsimp [s]
    nlinarith [mul_le_mul_of_nonneg_left hp1 hD.le]
  obtain ⟨μ,hμ⟩ := finiteReportStat_triple_realization A a ha ha1 (rescueSelect D)
  refine ⟨μ,?_⟩
  intro w
  rw [hμ]
  have hsep' := finiteReportStat_separation A a ha ha1 hlam hδ.le hz D (ε+s) hD he'
    m0 m1 hm0 hm1 hsep hr w
  have hgain := finiteReportStat_pair_gain A a ha ha1 hlam ⟨hz.1.le,hz.2⟩
    D (ε+s) p hD he' w (hr w) hsep'
  change _≤ε-D*p/128
  dsimp [s] at hgain
  nlinarith [mul_nonneg hD.le hp0.le,hgain]

#print axioms finiteReportStat_triple_realization
#print axioms native_strict_target_improvement
end
end O35Formal

