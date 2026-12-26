import Envelope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace O35Formal
noncomputable section

def labelCode (q : NativeLabel) : ℕ :=
  Encodable.encode (q.map Query.w)

theorem labelCode_injective : Function.Injective labelCode := by
  intro q q' h
  have h' := Encodable.encode_injective h
  cases q with
  | none => cases q' <;> simp_all
  | some x =>
    cases q' with
    | none => simp at h'
    | some y =>
      simp only [Option.map_some, Option.some.injEq] at h'
      cases x
      cases y
      simp_all

def maxCode : (n : ℕ) → NativePurePolicy n → ℕ
  | 0,_ => 0
  | n+1,t => max (labelCode t.1) (max (maxCode n t.2.1) (maxCode n t.2.2))

theorem maxCode_continuous : ∀ n, Continuous (maxCode n) := by
  intro n
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun t : NativeLabel × (NativePurePolicy n × NativePurePolicy n) =>
      max (labelCode t.1) (max (maxCode n t.2.1) (maxCode n t.2.2)))
    have h1 : Continuous (fun t : NativeLabel × (NativePurePolicy n × NativePurePolicy n) =>
        labelCode t.1) := (continuous_of_discreteTopology : Continuous labelCode).comp continuous_fst
    have h2 : Continuous (fun t : NativeLabel × (NativePurePolicy n × NativePurePolicy n) =>
        maxCode n t.2.1) := ih.comp (continuous_fst.comp continuous_snd)
    have h3 : Continuous (fun t : NativeLabel × (NativePurePolicy n × NativePurePolicy n) =>
        maxCode n t.2.2) := ih.comp (continuous_snd.comp continuous_snd)
    exact h1.max (h2.max h3)

def codeTail (n k : ℕ) : Set (NativePurePolicy n) := {t | k < maxCode n t}

theorem codeTail_measurable (n k : ℕ) : MeasurableSet (codeTail n k) :=
  measurableSet_lt measurable_const (maxCode_continuous n).measurable

theorem codeTail_antitone (n : ℕ) : Antitone (codeTail n) := by
  intro a b hab t ht
  exact lt_of_le_of_lt hab ht

theorem codeTail_tendsto (n : ℕ) (μ : NativePolicy n) :
    Tendsto (fun k => (μ : Measure (NativePurePolicy n)) (codeTail n k)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop
    (μ := (μ : Measure (NativePurePolicy n)))
    (fun k => (codeTail_measurable n k).nullMeasurableSet)
    (codeTail_antitone n) ⟨0, measure_ne_top _ _⟩
  have he : (⋂ k, codeTail n k) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hh := Set.mem_iInter.mp ht (maxCode n t)
    exact lt_irrefl _ (show maxCode n t < maxCode n t from hh)
  rw [he, measure_empty] at h
  exact h

theorem chooseCuts (n : ℕ) (μ : NativePolicy n) :
    ∃ cut : ℕ → ℕ, (∀ j, j ≤ cut j) ∧
      ∀ j, (μ : Measure (NativePurePolicy n)) (codeTail n (cut j)) ≤ (2⁻¹ : ℝ≥0∞)^(j+1) := by
  classical
  have h : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧
      (μ : Measure (NativePurePolicy n)) (codeTail n k) ≤ (2⁻¹ : ℝ≥0∞)^(j+1) := by
    intro j
    have he : 0 < (2⁻¹ : ℝ≥0∞)^(j+1) := pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
    have hh := (codeTail_tendsto n μ).eventually (gt_mem_nhds he)
    obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp hh
    exact ⟨max j k,le_max_left _ _,(hk _ (le_max_right _ _)).le⟩
  choose cut hc using h
  exact ⟨cut,fun j => (hc j).1,fun j => (hc j).2⟩

def gaugeBase (cut : ℕ → ℕ) (k : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range k, if cut j < k then (1:ℝ) else 0

theorem gaugeBase_nonneg (cut : ℕ → ℕ) (k : ℕ) : 0 ≤ gaugeBase cut k := by
  unfold gaugeBase
  have h : 0 ≤ ∑ j ∈ Finset.range k, if cut j < k then (1:ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro j hj
    split <;> norm_num
  linarith

theorem gaugeBase_mono (cut : ℕ → ℕ) : Monotone (gaugeBase cut) := by
  intro a b hab
  unfold gaugeBase
  apply add_le_add_right
  calc
    _ ≤ ∑ j ∈ Finset.range b, if cut j < a then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      intro j hj hja
      split <;> norm_num
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : cut j < a
      · simp [h,lt_of_lt_of_le h hab]
      · simp [h]; split <;> norm_num

theorem gaugeBase_coercive (cut : ℕ → ℕ) (R : ℝ) :
    {k : ℕ | gaugeBase cut k ≤ R}.Finite := by
  classical
  obtain ⟨L,hL⟩ := exists_nat_gt R
  let M := L + (Finset.range L).sup cut
  apply (Set.finite_Iic M).subset
  intro k hk
  by_contra! hn
  have hM : M < k := lt_of_not_ge (fun h => hn h)
  dsimp [M] at hM
  have hsub : Finset.range L ⊆ Finset.range k := by
    apply Finset.range_mono
    omega
  have hle : (L:ℝ) ≤ gaugeBase cut k := by
    have hsum : (∑ j ∈ Finset.range L, if cut j < k then (1:ℝ) else 0) = L := by
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
      · simp
      · intro j hj
        have h := Finset.le_sup (f:=cut) hj
        have ht : cut j < k := by omega
        simp [ht]
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j => if cut j < k then (1:ℝ) else 0)
      hsub (by intro j hj hj'; split <;> norm_num)
    unfold gaugeBase
    linarith
  have h : gaugeBase cut k ≤ R := hk
  linarith

def chosenGauge (n : ℕ) (cut : ℕ → ℕ) (q : NativeLabel) : ℝ :=
  if q = none then 0 else gaugeBase cut (labelCode q)/(2*((n:ℝ)+1))

theorem chosenGauge_nonneg (n : ℕ) (cut : ℕ → ℕ) (q : NativeLabel) :
    0 ≤ chosenGauge n cut q := by
  unfold chosenGauge
  split
  · norm_num
  · exact div_nonneg (gaugeBase_nonneg cut _) (by positivity)

theorem chosenGauge_idle (n : ℕ) (cut : ℕ → ℕ) : chosenGauge n cut none = 0 := by
  simp [chosenGauge]

theorem chosenGauge_coercive (n : ℕ) (cut : ℕ → ℕ) (R : ℝ) :
    {q | chosenGauge n cut q ≤ R}.Finite := by
  classical
  have h := (gaugeBase_coercive cut (R*(2*((n:ℝ)+1)))).preimage labelCode_injective.injOn
  apply (h.union (Set.finite_singleton (none : NativeLabel))).subset
  intro q hq
  by_cases hq0 : q=none
  · exact Or.inr hq0
  · left
    change gaugeBase cut (labelCode q) ≤ _
    have hh : chosenGauge n cut q ≤ R := hq
    simpa [chosenGauge,hq0,div_le_iff₀ (by positivity : 0 < 2*((n:ℝ)+1))] using hh

theorem fairCost_maxCode_bound (c : NativeLabel → ℝ) (n : ℕ) (g : ℕ → ℝ)
    (hg : Monotone g) (hc : ∀ q, c q ≤ g (labelCode q)) :
    ∀ t : NativePurePolicy n, fairCost c n t ≤ (n:ℝ)*g (maxCode n t) := by
  induction n with
  | zero => intro t; norm_num [fairCost]
  | succ n ih =>
    intro t
    have hq := (hc t.1).trans (hg (le_max_left _ _ : labelCode t.1 ≤ maxCode (n+1) t))
    change c t.1 ≤ g (maxCode (n+1) t) at hq
    have hl := (ih t.2.1).trans (mul_le_mul_of_nonneg_left (hg (show maxCode n t.2.1 ≤ maxCode (n+1) t by
      exact (le_max_left _ _).trans (le_max_right _ _))) (by positivity : 0 ≤ (n:ℝ)))
    have hr := (ih t.2.2).trans (mul_le_mul_of_nonneg_left (hg (show maxCode n t.2.2 ≤ maxCode (n+1) t by
      exact (le_max_right _ _).trans (le_max_right _ _))) (by positivity : 0 ≤ (n:ℝ)))
    simp only [fairCost,Nat.cast_succ]
    nlinarith

theorem chosenGauge_cost_bound (n : ℕ) (cut : ℕ → ℕ) (t : NativePurePolicy n) :
    fairCost (chosenGauge n cut) n t ≤ gaugeBase cut (maxCode n t)/2 := by
  have h := fairCost_maxCode_bound (chosenGauge n cut) n
    (fun k => gaugeBase cut k/(2*((n:ℝ)+1)))
    (fun a b hab => div_le_div_of_nonneg_right (gaugeBase_mono cut hab) (by positivity))
    (by intro q; unfold chosenGauge; split
        · exact div_nonneg (gaugeBase_nonneg cut _) (by positivity)
        · exact le_rfl) t
  apply h.trans
  have h0 := gaugeBase_nonneg cut (maxCode n t)
  have hp : 0 < 2*((n:ℝ)+1) := by positivity
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp).2
  nlinarith

theorem gaugeBase_le_tsum (n : ℕ) (cut : ℕ → ℕ) (t : NativePurePolicy n) :
    ENNReal.ofReal (gaugeBase cut (maxCode n t)) ≤
      1 + ∑' j, (codeTail n (cut j)).indicator (fun _ => (1:ℝ≥0∞)) t := by
  classical
  unfold gaugeBase
  rw [ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1)
    (Finset.sum_nonneg (by intro j hj; split <;> norm_num)), ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg (by intro j hj; split <;> norm_num)]
  apply add_le_add_right
  calc
    _ = ∑ j ∈ Finset.range (maxCode n t),
         (codeTail n (cut j)).indicator (fun _ => (1:ℝ≥0∞)) t := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : cut j < maxCode n t <;> simp [codeTail,Set.indicator,h]
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem gaugeBase_integral (n : ℕ) (μ : NativePolicy n) (cut : ℕ → ℕ)
    (hcut : ∀ j, (μ : Measure (NativePurePolicy n)) (codeTail n (cut j)) ≤
        (2⁻¹:ℝ≥0∞)^(j+1)) :
    (∫⁻ t, ENNReal.ofReal (gaugeBase cut (maxCode n t)) ∂(μ : Measure (NativePurePolicy n))) ≤ 2 := by
  calc
    _ ≤ ∫⁻ t, 1 + ∑' j, (codeTail n (cut j)).indicator (fun _ => (1:ℝ≥0∞)) t
        ∂(μ : Measure (NativePurePolicy n)) := lintegral_mono (gaugeBase_le_tsum n cut)
    _ = 1 + ∑' j, (μ : Measure (NativePurePolicy n)) (codeTail n (cut j)) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun j => ((measurable_const.indicator (codeTail_measurable n (cut j)))).aemeasurable)]
      congr 1
      apply tsum_congr
      intro j
      exact lintegral_indicator_one (codeTail_measurable n (cut j))
    _ ≤ 1 + ∑' j, (2⁻¹:ℝ≥0∞)^(j+1) := add_le_add_right (ENNReal.tsum_le_tsum hcut) 1
    _ = 2 := by
      simp only [pow_succ']
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
      have hh : (2:ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      rw [hh]
      norm_num

theorem native_coercive_gauge_exists (n : ℕ) (μ : NativePolicy n) :
    ∃ c : NativeLabel → ℝ, (∀ q, 0 ≤ c q) ∧ c none=0 ∧
      (∀ q, q ≠ none → 0 < c q) ∧
      (∀ R : ℝ, {q | c q ≤ R}.Finite) ∧
      (∫⁻ t, ENNReal.ofReal (fairCost c n t) ∂(μ : Measure (NativePurePolicy n))) ≤ 1 := by
  obtain ⟨cut,hc,hcut⟩ := chooseCuts n μ
  refine ⟨chosenGauge n cut,chosenGauge_nonneg n cut,chosenGauge_idle n cut,?_,
    chosenGauge_coercive n cut,?_⟩
  · intro q hq
    unfold chosenGauge
    rw [if_neg hq]
    apply div_pos _ (by positivity)
    unfold gaugeBase
    have h : 0 ≤ ∑ j ∈ Finset.range (labelCode q), if cut j < labelCode q then (1:ℝ) else 0 := by
      apply Finset.sum_nonneg
      intro i hi
      split <;> norm_num
    linarith
  · calc
      _ ≤ ∫⁻ t, (1/2:ℝ≥0∞)*ENNReal.ofReal (gaugeBase cut (maxCode n t))
          ∂(μ : Measure (NativePurePolicy n)) := by
        apply lintegral_mono
        intro t
        have h := ENNReal.ofReal_le_ofReal (chosenGauge_cost_bound n cut t)
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)⁻¹)] at h
        simpa [ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2:ℝ))] using h
      _ = (1/2:ℝ≥0∞)*(∫⁻ t, ENNReal.ofReal (gaugeBase cut (maxCode n t))
          ∂(μ : Measure (NativePurePolicy n))) := by
        apply lintegral_const_mul
        exact (measurable_of_countable (gaugeBase cut)).comp (maxCode_continuous n).measurable |>.ennreal_ofReal
      _ ≤ (1/2:ℝ≥0∞)*2 := by gcongr; exact gaugeBase_integral n μ cut hcut
      _ = 1 := by
        rw [one_div]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

#print axioms chosenGauge_cost_bound
#print axioms gaugeBase_integral
#print axioms native_coercive_gauge_exists

#print axioms labelCode_injective
#print axioms maxCode_continuous
#print axioms codeTail_tendsto
#print axioms chooseCuts
#print axioms gaugeBase_mono
#print axioms gaugeBase_coercive
#print axioms chosenGauge_coercive
#print axioms fairCost_maxCode_bound
end
end O35Formal

