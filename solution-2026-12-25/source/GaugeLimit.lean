import NativePolicy
import Mathlib.Tactic.GCongr

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace O35Formal
noncomputable section

def gaugeR (k : ℕ) : ℝ≥0 := 2^(k+1)
def gaugeTail (k : ℕ) : ℝ≥0 := (1/2)^k

theorem gaugeR_pos (k : ℕ) : 0 < gaugeR k := by unfold gaugeR; positivity

theorem gaugeTail_mul (k : ℕ) : gaugeTail k * gaugeR k = 2 := by
  apply NNReal.eq
  push_cast
  unfold gaugeR gaugeTail
  simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  rw [pow_succ,div_pow,one_pow]
  field_simp

theorem gaugeTail_tendsto : Tendsto gaugeTail atTop (𝓝 0) := by
  unfold gaugeTail
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def gaugeCompacts (n : ℕ) (c : NativeLabel → ℝ) (k : ℕ) : Set (NativePurePolicy n) :=
  treesWithin {q | c q ≤ (2:ℝ)^n*(gaugeR k : ℝ)} n

theorem gaugeCompacts_compact (n : ℕ) (c : NativeLabel → ℝ)
    (hc : ∀ R : ℝ, {q | c q ≤ R}.Finite) : ∀ k, IsCompact (gaugeCompacts n c k) := by
  intro k
  exact treesWithin_compact _ (hc _).isCompact n

theorem gaugeCompacts_mono (n : ℕ) (c : NativeLabel → ℝ) : Monotone (gaugeCompacts n c) := by
  intro i j hij
  apply treesWithin_mono
  intro q hq
  have hR : (gaugeR i : ℝ) ≤ (gaugeR j : ℝ) := by
    unfold gaugeR
    push_cast
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_right hij 1)
  exact le_trans hq (mul_le_mul_of_nonneg_left hR (by positivity))

/-- The fair-bit gauge bound gives a common compact exhaustion and tight
tail bounds for the actual native randomized policies. -/
theorem fair_gauge_tail (n : ℕ) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (μ : NativePolicy n)
    (hcost : (∫⁻ t, ENNReal.ofReal (fairCost c n t) ∂(μ : Measure (NativePurePolicy n))) ≤ 2) :
    ∀ k, μ (gaugeCompacts n c k)ᶜ ≤ gaugeTail k := by
  intro k
  let R := gaugeR k
  have hR : 0 < R := gaugeR_pos k
  have hRr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hmeas : AEMeasurable (fun t : NativePurePolicy n => ENNReal.ofReal (fairCost c n t))
      (μ : Measure (NativePurePolicy n)) :=
    (ENNReal.continuous_ofReal.comp (continuous_fairCost c continuous_of_discreteTopology n)).measurable.aemeasurable
  have hmeasTail : (gaugeCompacts n c k)ᶜ ⊆
      {t : NativePurePolicy n | (R : ℝ≥0∞) ≤ ENNReal.ofReal (fairCost c n t)} := by
    intro t ht
    have hgt : (R : ℝ) < fairCost c n t := by
      by_contra! h
      exact ht (fairCost_sublevel c hc n t (R : ℝ) hRr.le h)
    change (R : ℝ≥0∞) ≤ ENNReal.ofReal (fairCost c n t)
    have h := ENNReal.ofReal_le_ofReal hgt.le
    simpa using h
  have hR0 : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hmark := meas_ge_le_lintegral_div hmeas hR0 hRtop
  have hb : (2 : ℝ≥0∞)/(R : ℝ≥0∞) ≤ (gaugeTail k : ℝ≥0∞) := by
    apply (ENNReal.div_le_iff hR0 hRtop).2
    rw [← ENNReal.coe_mul]
    norm_cast
    exact (gaugeTail_mul k).ge
  have hcostDiv : (∫⁻ t, ENNReal.ofReal (fairCost c n t) ∂(μ : Measure (NativePurePolicy n)))/(R : ℝ≥0∞) ≤ 2/(R : ℝ≥0∞) := by
    simp only [div_eq_mul_inv]
    gcongr
  have ht : (μ : Measure (NativePurePolicy n)) (gaugeCompacts n c k)ᶜ ≤ (gaugeTail k : ℝ≥0∞) :=
    (measure_mono hmeasTail).trans (hmark.trans (hcostDiv.trans hb))
  rw [ProbabilityMeasure.coeFn_def]
  simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top ht

/-- No exact-risk equality loophole remains in the countably infinite
rational-query policy space if the finite-world synthesis controls one
common coercive fair-bit gauge. -/
theorem native_uniform_gauge_limit (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (hcoercive : ∀ R : ℝ, {q | c q ≤ R}.Finite)
    (hfin : ∀ S : Finset (World lam δ ζ u K), ∀ e : ℝ, 0 < e →
      ∃ μ : NativePolicy n,
        (∫⁻ t, ENNReal.ofReal (fairCost c n t) ∂(μ : Measure (NativePurePolicy n))) ≤ 2 ∧
        ∀ w ∈ S, nativeExpectedRisk w n μ ≤ ε+e) :
    nativeFeasible lam δ ζ u K ε n := by
  apply native_uniform_tight_limit lam δ ζ u K hlam hz ε n (gaugeCompacts n c) gaugeTail
    gaugeTail_tendsto (gaugeCompacts_compact n c hcoercive) (gaugeCompacts_mono n c)
  intro S e he
  obtain ⟨μ,hcost,hr⟩ := hfin S e he
  exact ⟨μ,fair_gauge_tail n c hc μ hcost,hr⟩

#print axioms gaugeR_pos
#print axioms gaugeTail_mul
#print axioms gaugeTail_tendsto
#print axioms gaugeCompacts_compact
#print axioms gaugeCompacts_mono
#print axioms fair_gauge_tail
#print axioms native_uniform_gauge_limit
end
end O35Formal

