import BatchTree
import RankWeighted
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Native repetitions of the very same query. A five-read block returns the
true majority bit of its sampled observations. -/
def countedReads {Q Y : Type} (q : Q) (report : ℕ → Y) :
    (n : ℕ) → ℕ → FullTree Q Y n
  | 0,k => report k
  | n+1,k => (q,countedReads q report n k,countedReads q report n (k+1))

def majorityFive (p : ℝ) : ℝ := 10*p^3-15*p^4+6*p^5

theorem majorityFive_reflect (p : ℝ) : majorityFive (1-p)=1-majorityFive p := by
  unfold majorityFive; ring

theorem majorityFive_errorBound (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    0 ≤ majorityFive p ∧ majorityFive p ≤ 1 ∧ majorityFive p ≤ 10*p^3 := by
  have hnon : 0 ≤ majorityFive p := by
    unfold majorityFive
    nlinarith [mul_nonneg (pow_nonneg hp.1 3) (show 0 ≤ 10-15*p+6*p^2 by nlinarith [sq_nonneg (p-1),hp.2])]
  have h' : 0 ≤ majorityFive (1-p) := by
    unfold majorityFive
    have hq : 0 ≤ 1-p := sub_nonneg.mpr hp.2
    have hq1 : 1-p ≤ 1 := by linarith [hp.1]
    nlinarith [mul_nonneg (pow_nonneg hq 3) (show 0 ≤ 10-15*(1-p)+6*(1-p)^2 by nlinarith [sq_nonneg ((1-p)-1),hq1])]
  rw [majorityFive_reflect] at h'
  refine ⟨hnon,by linarith,?_⟩
  unfold majorityFive
  nlinarith [mul_nonneg (pow_nonneg hp.1 4) (show 0 ≤ 15-6*p by linarith [hp.2])]

theorem majorityFive_risk {Q Y : Type} (p : Q → ℝ) (q : Q) (l : Y → ℝ) (a b : Y) :
    fullRisk p l 5 (countedReads q (fun k => if k ≥ 3 then b else a) 5 0)=
      (1-majorityFive (p q))*l a+majorityFive (p q)*l b := by
  norm_num [countedReads,fullRisk,majorityFive]
  ring

/-- A prescribed adaptive binary tree with effective majority means is
compiled into five actual observations at each visited node. -/
def majorityCompile {Q Y : Type} : (n : ℕ) → FullTree Q Y n → FullTree Q Y (5*n)
  | 0,t => t
  | n+1,t => graftTree (5*n)
      (fun k => if k ≥ 3 then majorityCompile n t.2.2 else majorityCompile n t.2.1)
      5 (countedReads t.1 id 5 0)

theorem majorityCompile_risk {Q Y : Type} (p : Q → ℝ) (l : Y → ℝ) :
    ∀ n (t : FullTree Q Y n),
    fullRisk p l (5*n) (majorityCompile n t)=
      fullRisk (fun q => majorityFive (p q)) l n t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    change fullRisk p l (5*n+5) _ = _
    rw [majorityCompile,graftRisk]
    simp only [apply_ite,ih]
    simp only [fullRisk]
    have hr := majorityFive_risk p t.1
      (fun z : ℝ => z) (fullRisk (fun q => majorityFive (p q)) l n t.2.1)
      (fullRisk (fun q => majorityFive (p q)) l n t.2.2)
    norm_num [countedReads,fullRisk,majorityFive] at hr ⊢
    ring

#print axioms majorityFive_reflect
#print axioms majorityFive_errorBound
#print axioms majorityFive_risk
#print axioms majorityCompile_risk
end
end O35Formal

