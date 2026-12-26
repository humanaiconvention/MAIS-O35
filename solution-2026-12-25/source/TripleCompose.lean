import BatchTree
import Mixture
open Set Finset MeasureTheory
open scoped NNReal ENNReal
namespace O35Formal
noncomputable section

/-- A finite indexed probability law pushed directly to actual native pure
trees; repeated identical trees cause no issue. -/
def indexedLaw {I T : Type} [MeasurableSpace T] (S : Finset I) (a : I → ℝ)
    (f : I → T) (ha : ∀ i∈S,0 ≤ a i) (hs : ∑ i∈S,a i=1) : ProbabilityMeasure T :=
  ⟨∑ i∈S,ENNReal.ofReal (a i) • Measure.dirac (f i),⟨by
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg ha,hs,ENNReal.ofReal_one]⟩⟩

theorem indexedLaw_integral {I T : Type} [MeasurableSpace T] [MeasurableSingletonClass T]
    (S : Finset I) (a : I → ℝ) (f : I → T) (g : T → ℝ)
    (ha : ∀ i∈S,0 ≤ a i) (hs : ∑ i∈S,a i=1) :
    (∫ t,g t ∂(indexedLaw S a f ha hs : Measure T))=∑ i∈S,a i*g (f i) := by
  unfold indexedLaw
  change (∫ t,g t ∂(∑ i∈S, ENNReal.ofReal (a i) • Measure.dirac (f i)))=_
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (ha i hi),smul_eq_mul]
  · intro i hi
    exact (integrable_dirac (by simp : ‖g (f i)‖ₑ < ∞)).smul_measure (by simp)

/-- Three independent executions of preselected pure policies, with an
arbitrary observable terminal selector. No hidden model enters the tree. -/
def tripleFullTree {Q Y Z : Type} (n : ℕ) (t1 t2 t3 : FullTree Q Y n)
    (selector : Y → Y → Y → Z) : FullTree Q Z (n+n+n) :=
    graftTree (n+n) (fun y1 => graftTree n (fun y2 =>
      mapFullTree (selector y1 y2) n t3) n t2) n t1

theorem tripleFullRisk {Q Y Z : Type} (p : Q → ℝ) (l : Z → ℝ) (n : ℕ)
    (t1 t2 t3 : FullTree Q Y n) (selector : Y → Y → Y → Z) :
    fullRisk p l (n+n+n) (tripleFullTree n t1 t2 t3 selector) =
      fullRisk p (fun y1 => fullRisk p (fun y2 => fullRisk p (fun y3 => l (selector y1 y2 y3)) n t3) n t2) n t1 := by
  unfold tripleFullTree
  rw [graftRisk]
  simp only [graftRisk,mapFullRisk]

#print axioms indexedLaw_integral
#print axioms tripleFullRisk
end
end O35Formal

