import BatchTree
import AdaptiveMoment
import Mathlib.Analysis.SpecialFunctions.Exp
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- A fixed number of observable transitions, each a real finite read tree.
No hidden state is used in compilation. -/
def iterateBlock {Q X : Type} (m : ℕ) (step : X → FullTree Q X m) :
    (T : ℕ) → X → FullTree Q X (m*T)
  | 0,x => x
  | T+1,x => graftTree (m*T) (iterateBlock m step T) m (step x)

theorem blockDrift_iterate {Q X : Type} (p : Q → ℝ)
    (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1)
    (m : ℕ) (step : X → FullTree Q X m) (V : X → ℝ) (β t : ℝ)
    (hβ : 0 ≤ β)
    (hstep : ∀ x, fullRisk p (fun y => Real.exp (-t*V y)) m (step x)
      ≤ β*Real.exp (-t*V x)) :
    ∀ T x, fullRisk p (fun y => Real.exp (-t*V y)) (m*T) (iterateBlock m step T x)
      ≤ β^T*Real.exp (-t*V x) := by
  intro T
  induction T with
  | zero => intro x; simp [iterateBlock,fullRisk]
  | succ T ih =>
    intro x
    change fullRisk p _ (m*T+m) _ ≤ _
    rw [iterateBlock,graftRisk]
    have h := fullRisk_mono' p hp
      (fun x => fullRisk p (fun y => Real.exp (-t*V y)) (m*T) (iterateBlock m step T x))
      (fun x => β^T*Real.exp (-t*V x)) ih m (step x)
    rw [fullRisk_mul'] at h
    have h' := mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hβ T)
    rw [pow_succ]
    nlinarith [h,h']

/-- A backtracking transition only needs a lower bound on every leaf's
progress and an upper bound on the probability of a wrong transition. This
calculation treats a persistent response table exactly at every state. -/
theorem blockDrift_from_good {Q X : Type} (p : Q → ℝ)
    (hp : ∀ q,0 ≤ p q ∧ p q ≤ 1) (m : ℕ) (tree : FullTree Q X m)
    (V : X → ℝ) (x : X) (ρ t : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (ht : 0 ≤ t)
    (hleaf : ∀ b, V x-1 ≤ V (adaptiveReport m tree b))
    (hbad : fullRisk p (fun y => if V y < V x+1 then (1:ℝ) else 0) m tree ≤ ρ) :
    fullRisk p (fun y => Real.exp (-t*V y)) m tree ≤
      ((1-ρ)*Real.exp (-t)+ρ*Real.exp t)*Real.exp (-t*V x) := by
  classical
  let g := Real.exp (-t*V x)
  let A := Real.exp (-t)*g
  let B := (Real.exp t-Real.exp (-t))*g
  have hg : 0 ≤ g := Real.exp_nonneg _
  have hB : 0 ≤ B := mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) hg
  let loss := fun y => A+B*(if V y < V x+1 then (1:ℝ) else 0)
  have hpoint (b : Fin m → Bool) : Real.exp (-t*V (adaptiveReport m tree b)) ≤
      loss (adaptiveReport m tree b) := by
    let y := adaptiveReport m tree b
    change Real.exp (-t*V y) ≤ loss y
    by_cases hy : V y < V x+1
    · simp only [loss,hy,if_true,mul_one]
      have h := Real.exp_le_exp.mpr (show -t*V y ≤ t+(-t*V x) by
        have hh' := mul_le_mul_of_nonneg_left (hleaf b) ht
        dsimp [y]; nlinarith)
      rw [Real.exp_add] at h
      dsimp [A,B,g]
      nlinarith
    · simp only [loss,hy,if_false,mul_zero,add_zero]
      have h := Real.exp_le_exp.mpr (show -t*V y ≤ -t+(-t*V x) by
        have hh' := mul_le_mul_of_nonneg_left (le_of_not_gt hy) ht
        nlinarith)
      rw [Real.exp_add] at h
      exact h
  have hh : fullRisk p (fun y => Real.exp (-t*V y)) m tree ≤ fullRisk p loss m tree := by
    rw [adaptiveRisk_sum,adaptiveRisk_sum]
    apply Finset.sum_le_sum
    intro b hb
    exact mul_le_mul_of_nonneg_left (hpoint b) (adaptiveProb_nonneg p hp m tree b)
  have hl : fullRisk p loss m tree ≤ A+B*ρ := by
    unfold loss
    rw [fullRisk_add',fullRisk_const',fullRisk_mul']
    exact add_le_add_right (mul_le_mul_of_nonneg_left hbad hB) _
  calc
    _ ≤ A+B*ρ := hh.trans hl
    _ = _ := by dsimp [A,B,g]; ring

/-- Wrong terminal region is controlled by the same exponential drift,
without a union bound over the number of possible visited nodes. -/
theorem blockDrift_tail {Q X : Type} (p : Q → ℝ)
    (hp : ∀ q,0 ≤ p q ∧ p q ≤ 1) (m : ℕ)
    (step : X → FullTree Q X m) (V : X → ℝ) (ρ t : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (ht : 0 ≤ t)
    (hleaf : ∀ x b, V x-1 ≤ V (adaptiveReport m (step x) b))
    (hbad : ∀ x, fullRisk p (fun y => if V y < V x+1 then (1:ℝ) else 0) m (step x) ≤ ρ)
    (T : ℕ) (x : X) (d : ℝ) :
    fullRisk p (fun y => if V y < d then (1:ℝ) else 0) (m*T) (iterateBlock m step T x)
      ≤ Real.exp (t*(d-V x))*(((1-ρ)*Real.exp (-t)+ρ*Real.exp t)^T) := by
  classical
  let β := (1-ρ)*Real.exp (-t)+ρ*Real.exp t
  have hb : 0 ≤ β := add_nonneg (mul_nonneg (sub_nonneg.mpr hρ.2) (Real.exp_nonneg _)) (mul_nonneg hρ.1 (Real.exp_nonneg _))
  have hi := blockDrift_iterate p hp m step V β t hb
    (fun x => blockDrift_from_good p hp m (step x) V x ρ t hρ ht (hleaf x) (hbad x)) T x
  have hpoint (y : X) : (if V y < d then (1:ℝ) else 0) ≤ Real.exp (t*d)*Real.exp (-t*V y) := by
    rw [←Real.exp_add]
    split
    · rename_i hy
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hh' := mul_le_mul_of_nonneg_left hy.le ht
      linarith
    · positivity
  have h := fullRisk_mono' p hp
    (fun y => if V y < d then (1:ℝ) else 0)
    (fun y => Real.exp (t*d)*Real.exp (-t*V y)) hpoint
    (m*T) (iterateBlock m step T x)
  rw [fullRisk_mul'] at h
  calc
    _ ≤ Real.exp (t*d)*(β^T*Real.exp (-t*V x)) :=
      h.trans (mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _))
    _ = _ := by
      change _ = Real.exp (t*(d-V x))*β^T
      rw [mul_sub,sub_eq_add_neg,Real.exp_add]
      ring_nf

#print axioms blockDrift_iterate
#print axioms blockDrift_from_good
#print axioms blockDrift_tail
end
end O35Formal

