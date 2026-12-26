import WeightedProbe
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Every possible internal midpoint appears exactly once in the charge,
even when center values repeat. -/
theorem rankCharge_Ico {Q : Type} (p : Q → ℝ) (probe : ℝ → Q)
    (c : ℕ → ℝ) (s : ℝ) :
    ∀ n lo, rankCharge p probe c s n lo =
      ∑ j ∈ Finset.Ico lo (lo+2^n-1),
        let a := (c j+c (j+1))/2
        2*(1-p (probe a))*max 0 (s-a)+2*p (probe a)*max 0 (a-s) := by
  let f := fun j : ℕ =>
    let a := (c j+c (j+1))/2
    2*(1-p (probe a))*max 0 (s-a)+2*p (probe a)*max 0 (a-s)
  intro n
  induction n with
  | zero => intro lo; simp [rankCharge]
  | succ n ih =>
    intro lo
    let mid := lo+2^n
    have h2 : 0 < 2^n := by positivity
    have hmid : lo ≤ mid-1 := by dsimp [mid]; omega
    have hind : mid-1+1=mid := by dsimp [mid]; omega
    have hend : lo+2^(n+1)-1=mid+2^n-1 := by dsimp [mid]; rw [pow_succ]; omega
    have hrest : mid ≤ mid+2^n-1 := by omega
    have hsum := Finset.sum_Ico_succ_top hmid f
    rw [hind] at hsum
    have hcon := Finset.sum_Ico_consecutive f (by dsimp [mid]; omega : lo ≤ mid) hrest
    change rankCharge p probe c s (n+1) lo = ∑ j ∈ Finset.Ico lo (lo+2^(n+1)-1), f j
    rw [hend,← hcon,hsum]
    simp only [rankCharge,ih]
    change 2*(1-p (probe ((c (mid-1)+c mid)/2)))*max 0 (s-(c (mid-1)+c mid)/2)+
      2*p (probe ((c (mid-1)+c mid)/2))*max 0 ((c (mid-1)+c mid)/2-s)
      +(∑ j ∈ Finset.Ico lo (mid-1), f j)+(∑ j ∈ Finset.Ico mid (mid+2^n-1), f j)=_
    dsimp [f]
    rw [hind]
    ring

#print axioms rankCharge_Ico


end
end O35Formal

