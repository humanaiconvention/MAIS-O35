import NativeModel
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactness.Compact

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace O35Formal
noncomputable section

/-- One single law satisfies every (possibly uncountable) world risk constraint
when finite subfamilies have arbitrarily small slack in a common tight
probability class.  Compactness is a Mathlib theorem, not an axiom. -/
theorem compact_probability_fip
    {E W : Type} [MeasurableSpace E] [TopologicalSpace E] [T2Space E] [BorelSpace E]
    (K : ℕ → Set E) (u : ℕ → ℝ≥0)
    (hu : Tendsto u atTop (𝓝 0)) (hK : ∀ n, IsCompact (K n)) (hm : Monotone K)
    (r : W → BoundedContinuousFunction E ℝ) (target : W → ℝ)
    (hfin : ∀ S : Finset W, ∀ e : ℝ, 0 < e →
      ∃ μ : ProbabilityMeasure E, (∀ n, μ (K n)ᶜ ≤ u n) ∧
      ∀ w ∈ S, (∫ x, r w x ∂(μ : Measure E)) ≤ target w+e) :
    ∃ μ : ProbabilityMeasure E, (∀ n, μ (K n)ᶜ ≤ u n) ∧
      ∀ w, (∫ x, r w x ∂(μ : Measure E)) ≤ target w := by
  classical
  let C : Set (ProbabilityMeasure E) := {μ | ∀ n, μ (K n)ᶜ ≤ u n}
  have hc : IsCompact C :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu hK (.inr hm)
  let T : W × ℕ → Set (ProbabilityMeasure E) :=
    fun i => {μ | (∫ x, r i.1 x ∂(μ : Measure E)) ≤ target i.1+1/((i.2 : ℝ)+1)}
  have hTc (i : W × ℕ) : IsClosed (T i) := by
    apply isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (r i.1))
      continuous_const
  have htfin (S : Finset (W × ℕ)) : (C ∩ ⋂ i ∈ S, T i).Nonempty := by
    let n := S.sup Prod.snd
    have hn : 0 < (n : ℝ)+1 := by positivity
    let e : ℝ := 1/((n : ℝ)+1)
    have he : 0 < e := one_div_pos.mpr hn
    obtain ⟨μ,hμ,hR⟩ := hfin (S.image Prod.fst) e he
    refine ⟨μ,hμ,?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    have hle : i.2 ≤ n := Finset.le_sup (f := Prod.snd) hi
    have hle' : (i.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    have hp : 0 < (i.2 : ℝ)+1 := by positivity
    have he' : e ≤ 1/((i.2 : ℝ)+1) :=
      one_div_le_one_div_of_le hp (by linarith)
    have hr := hR i.1 (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    change (∫ x, r i.1 x ∂(μ : Measure E)) ≤ target i.1+1/((i.2 : ℝ)+1)
    linarith
  obtain ⟨μ,hμ,hR⟩ := hc.inter_iInter_nonempty T hTc htfin
  refine ⟨μ,hμ,?_⟩
  intro w
  by_contra! hw
  let d := (∫ x, r w x ∂(μ : Measure E))-target w
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  have hnpos : 0 < (n : ℝ)+1 := by positivity
  have hd' : 1/((n : ℝ)+1) < d := by
    apply (div_lt_iff₀ hnpos).2
    have h := (div_lt_iff₀ hd).1 hn
    nlinarith
  have hh := Set.mem_iInter.mp hR (w,n)
  change (∫ x, r w x ∂(μ : Measure E)) ≤ target w+1/((n : ℝ)+1) at hh
  dsimp [d] at hd'
  linarith

#print axioms compact_probability_fip
end
end O35Formal

