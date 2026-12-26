import Partition
import Osc
import NativeSegment

open Set MeasureTheory Filter
namespace O35Formal
noncomputable section

/-- A controlled absolutely continuous physical Bayes surface path.
The two monotone clocks bound variations of the scalar mixing control and
truncated logarithmic velocity. Regular times have full measure and are dense.
Uniform continuity is on fixed-mass nonnegative finite-prior slices. -/
structure NativeControlledPath {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (ε : ℝ) where
  T : ℝ
  T_nonneg : 0 ≤ T
  H : ℝ → (Option ↥S → ℝ) → ℝ
  v : ℝ → (Option ↥S → ℝ) → ℝ
  α : ℝ → ℝ
  A : ℝ → ℝ
  V : ℝ → ℝ
  regular : Set ℝ
  A_mono : MonotoneOn A (Icc 0 T)
  V_mono : MonotoneOn V (Icc 0 T)
  A_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ A t
  V_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ V t
  regular_dense : ∀ a b, 0 ≤ a → a < b → b ≤ T → ∃ t ∈ regular, t ∈ Ioo a b
  regular_ae : ∀ a b, 0 ≤ a → a < b → b ≤ T →
    ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ regular ∩ Ioo a b
  base : ∀ z, priorNonneg z → H 0 z = envelopeValue S c 0 z
  target : ∀ z, priorNonneg z → H T z ≤ ∑ i, z i*nativeTarget ε i
  half : ∀ t ∈ Icc 0 T, ∀ z, priorNonneg z → H t (fun i => z i/2) = H t z/2
  v_nonneg : ∀ t ∈ regular, t ∈ Icc 0 T → ∀ z, priorNonneg z → 0 ≤ v t z
  α_range : ∀ t ∈ regular, t ∈ Icc 0 T → 0 ≤ α t ∧ α t ≤ 1
  α_control : ∀ s ∈ regular, ∀ t ∈ regular, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
    |α t-α s| ≤ A t-A s
  v_control : ∀ s ∈ regular, ∀ t ∈ regular, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
    ∀ z, priorNonneg z → logDist (v t z) (v s z) ≤ V t-V s ∧
      logDist (v s z) (v t z) ≤ V t-V s
  integrable : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ z, priorNonneg z →
    IntervalIntegrable (fun t => v t z) volume a b
  integral_eq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ z, priorNonneg z →
    H a z-H b z = ∫ t in a..b, v t z
  continuous_splits : ∀ a ∈ Icc 0 T, ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc 0 T, |t-a| < d → ∀ q : NativeLabel,
      |H t z-H a z| ≤ e ∧
      |H t (splitPrior (auxMean S) z q false)-H a (splitPrior (auxMean S) z q false)| ≤ e ∧
      |H t (splitPrior (auxMean S) z q true)-H a (splitPrior (auxMean S) z q true)| ≤ e
  local_ineq : ∀ t ∈ regular, t ∈ Icc 0 T → ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
    ∃ q : NativeLabel, α t*v t z-e ≤ defic (H t) z
      (splitPrior (auxMean S) z q false) (splitPrior (auxMean S) z q true)
      (priceAt (auxPrice c) z q) -
      (1-α t)*(v t (splitPrior (auxMean S) z q false)+v t (splitPrior (auxMean S) z q true))

def NativeControlledPath.clock {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    {S : Finset (World lam δ ζ u K)} {c ε} (P : NativeControlledPath S c ε) (t : ℝ) : ℝ :=
  t+P.A t+P.V t

theorem NativeControlledPath.clock_mono {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    {S : Finset (World lam δ ζ u K)} {c ε} (P : NativeControlledPath S c ε) :
    MonotoneOn P.clock (Icc 0 P.T) := by
  intro s hs t ht hst
  unfold NativeControlledPath.clock
  linarith [P.A_mono hs ht hst,P.V_mono hs ht hst]

theorem native_idle_split {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (z : Option ↥S → ℝ) (b : Bool) :
    splitPrior (auxMean S) z none b = fun i => z i/2 := by
  funext i
  cases i <;> cases b <;> simp [splitPrior,auxMean,nativeLabelMean,bitMass] <;> ring

theorem native_idle_price {W : Type} [Fintype W] (c : NativeLabel → ℝ)
    (hi : c none=0) (z : Option W → ℝ) : priceAt (auxPrice c) z none = 0 := by
  unfold priceAt
  apply Finset.sum_eq_zero
  intro i hi'
  cases i <;> simp [auxPrice,hi]

/-- All nonempty bins obey the short-arc lemma; empty bins use an idle
zero-price step, whose likelihood split preserves homogeneous loss. -/
theorem NativeControlledPath.bin_compiles {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    {S : Finset (World lam δ ζ u K)} {c ε} (P : NativeControlledPath S c ε)
    (hz : 0 ≤ ζ ∧ ζ < 1/2) (hi : c none=0) (j : ℕ) :
    ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
      ∃ q : NativeLabel,
        priceAt (auxPrice c) z q+
          P.H (acquisitionCut P.clock P.T j) (splitPrior (auxMean S) z q false)+
          P.H (acquisitionCut P.clock P.T j) (splitPrior (auxMean S) z q true) ≤
          P.H (acquisitionCut P.clock P.T (j+1)) z+e := by
  let a := acquisitionCut P.clock P.T j
  let b := acquisitionCut P.clock P.T (j+1)
  have ha := acquisitionCut_mem P.clock P.T P.T_nonneg j
  have hb := acquisitionCut_mem P.clock P.T P.T_nonneg (j+1)
  have hab : a ≤ b := acquisitionCut_mono P.clock P.T P.T_nonneg (by omega)
  change ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
    ∃ q : NativeLabel, priceAt (auxPrice c) z q+
      P.H a (splitPrior (auxMean S) z q false)+P.H a (splitPrior (auxMean S) z q true) ≤ P.H b z+e
  by_cases heq : a=b
  · intro z hzn e he
    refine ⟨none,?_⟩
    rw [native_idle_price c hi, native_idle_split, native_idle_split, P.half a ha z hzn, heq]
    linarith
  have hab' := lt_of_le_of_ne hab heq
  let reg := P.regular ∩ Ioo a b
  have hmem : ∀ t ∈ Ioo a b, t ∈ Icc 0 P.T := fun t ht => ⟨ha.1.trans ht.1.le,ht.2.le.trans hb.2⟩
  have hA : MonotoneOn P.A (Ioo a b) := fun s hs t ht hst => P.A_mono (hmem s hs) (hmem t ht) hst
  have hV : MonotoneOn P.V (Ioo a b) := fun s hs t ht hst => P.V_mono (hmem s hs) (hmem t ht) hst
  have hAU : BddAbove (P.A '' Ioo a b) := ⟨P.A b,by rintro _ ⟨t,ht,rfl⟩; exact P.A_mono (hmem t ht) hb ht.2.le⟩
  have hAL : BddBelow (P.A '' Ioo a b) := ⟨P.A a,by rintro _ ⟨t,ht,rfl⟩; exact P.A_mono ha (hmem t ht) ht.1.le⟩
  have hVU : BddAbove (P.V '' Ioo a b) := ⟨P.V b,by rintro _ ⟨t,ht,rfl⟩; exact P.V_mono (hmem t ht) hb ht.2.le⟩
  have hVL : BddBelow (P.V '' Ioo a b) := ⟨P.V a,by rintro _ ⟨t,ht,rfl⟩; exact P.V_mono ha (hmem t ht) ht.1.le⟩
  let aα := arcOsc P.A a b
  let av := arcOsc P.V a b
  have hα := arcOsc_nonneg P.A a b hab' hAU hAL
  have hv := arcOsc_nonneg P.V a b hab' hVU hVL
  have hbudget : b-a+aα+av ≤ 1/2 := by
    apply arcOsc_budget P.A P.V a b hab' hA hV hAU hAL hVU hVL
    intro s hs t ht hst
    have h1 := acquisitionCut_bin P.clock P.T P.T_nonneg P.clock_mono j s hs.1 hs.2
    have h2 := acquisitionCut_bin P.clock P.T P.T_nonneg P.clock_mono j t ht.1 ht.2
    unfold NativeControlledPath.clock at h1 h2
    push_cast at h2
    linarith
  apply native_arc_compiler S c hz (P.H a) (P.H b) P.H P.v P.α reg aα hα
  · intro t ht
    exact P.α_range t ht.1 (hmem t ht.2)
  · intro s hs t ht
    rcases le_total s t with hst|hts
    · have h := P.α_control s hs.1 t ht.1 (hmem s hs.2) (hmem t ht.2) hst
      have hh := arcOsc_diff P.A a b s t hs.2 ht.2 hAU hAL
      linarith [(abs_le.mp h).2]
    · have h := P.α_control t ht.1 s hs.1 (hmem t ht.2) (hmem s hs.2) hts
      have hh := arcOsc_diff P.A a b t s ht.2 hs.2 hAU hAL
      linarith [(abs_le.mp h).1]
  · intro t ht z hzn
    exact P.v_nonneg t ht.1 (hmem t ht.2) z hzn
  · intro s hs z hzn
    rw [P.integral_eq a b ha.1 hab hb.2 z hzn]
    apply native_interval_domination a b aα av hab hα hv hbudget (fun t => P.v t z) s
      (P.v_nonneg s hs.1 (hmem s hs.2) z hzn) (P.integrable a b ha.1 hab hb.2 z hzn)
    filter_upwards [P.regular_ae a b ha.1 hab' hb.2] with t ht
    refine ⟨P.v_nonneg t ht.1 (hmem t ht.2) z hzn,?_⟩
    rcases le_total s t with hst|hts
    · exact (P.v_control s hs.1 t ht.1 (hmem s hs.2) (hmem t ht.2) hst z hzn).1.trans
        (arcOsc_diff P.V a b s t hs.2 ht.2 hVU hVL)
    · exact (P.v_control t ht.1 s hs.1 (hmem t ht.2) (hmem s hs.2) hts z hzn).2.trans
        (arcOsc_diff P.V a b t s ht.2 hs.2 hVU hVL)
  · intro t ht z hzn e he
    exact P.local_ineq t ht.1 (hmem t ht.2) z hzn e he
  · intro z hzn e he
    obtain ⟨d,hd,hnear⟩ := P.continuous_splits a ha z hzn e he
    let m := min b (a+d/2)
    have ham : a < m := lt_min hab' (by linarith)
    have hmb : m ≤ b := min_le_left _ _
    obtain ⟨t,ht,htm⟩ := P.regular_dense a m ha.1 ham (hmb.trans hb.2)
    have ht' : t ∈ Ioo a b := ⟨htm.1,htm.2.trans_le hmb⟩
    refine ⟨t,⟨ht,ht'⟩,hnear t (hmem t ht') ?_⟩
    rw [abs_of_pos (sub_pos.mpr htm.1)]
    have hm' : m ≤ a+d/2 := min_le_right _ _
    linarith [htm.2]
  · intro z hzn e he
    obtain ⟨d,hd,hnear⟩ := P.continuous_splits b hb z hzn e he
    let m := max a (b-d/2)
    have hmb : m < b := max_lt hab' (by linarith)
    have ham : a ≤ m := le_max_left _ _
    obtain ⟨t,ht,htm⟩ := P.regular_dense m b (ha.1.trans ham) hmb hb.2
    have ht' : t ∈ Ioo a b := ⟨ham.trans_lt htm.1,htm.2⟩
    refine ⟨t,⟨ht,ht'⟩,hnear t (hmem t ht') ?_⟩
    rw [abs_of_neg (sub_neg.mpr htm.2)]
    have hm' : b-d/2 ≤ m := le_max_right _ _
    linarith [htm.1]

theorem NativeControlledPath.compile {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    {S : Finset (World lam δ ζ u K)} {c ε} (P : NativeControlledPath S c ε)
    (hz : 0 ≤ ζ ∧ ζ < 1/2) (hi : c none=0) (n : ℕ) (hn : P.clock P.T ≤ (n:ℝ)/2) :
    NativeEnvelope S c ε n := by
  refine ⟨fun j => P.H (acquisitionCut P.clock P.T j),?_,?_,?_⟩
  · intro z hzn e he
    have h0 := acquisitionCut_zero P.clock P.T P.T_nonneg (fun t ht => by
      unfold NativeControlledPath.clock
      linarith [P.A_nonneg t ht,P.V_nonneg t ht])
    dsimp only
    rw [h0,P.base z hzn]
    exact envelopeValue_base S c z e he
  · intro j z hj hzn e he
    exact P.bin_compiles hz hi j z hzn e he
  · intro z hzn
    dsimp only
    rw [acquisitionCut_end P.clock P.T P.T_nonneg n hn]
    exact P.target z hzn

theorem controlled_paths_to_native_feasible (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q) (hi : c none=0)
    (hco : ∀ R : ℝ, {q | c q ≤ R}.Finite)
    (hpath : ∀ S : Finset (World lam δ ζ u K), ∃ P : NativeControlledPath S c ε, P.clock P.T ≤ (n:ℝ)/2) :
    nativeFeasible lam δ ζ u K ε n := by
  apply native_envelopes_to_uniform lam δ ζ u K hlam hz ε n c hc hi hco
  intro S
  obtain ⟨P,hP⟩ := hpath S
  exact P.compile hz hi n hP

#print axioms NativeControlledPath.clock_mono
#print axioms native_idle_split
#print axioms native_idle_price
#print axioms NativeControlledPath.bin_compiles
#print axioms NativeControlledPath.compile
#print axioms controlled_paths_to_native_feasible
end
end O35Formal
