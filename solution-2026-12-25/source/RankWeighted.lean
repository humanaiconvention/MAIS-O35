import RankSearch
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Expected wrong-direction charge over every potential comparison in the
public rank tree. It is a deterministic upper bound, using the same persistent
table for all terms, on the total charge along the executed path. -/
def rankCharge {Q : Type} (p : Q → ℝ) (probe : ℝ → Q)
    (c : ℕ → ℝ) (s : ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | n+1,lo =>
    let mid := lo+2^n
    let a := (c (mid-1)+c mid)/2
    2*(1-p (probe a))*max 0 (s-a) + 2*p (probe a)*max 0 (a-s) +
      rankCharge p probe c s n lo + rankCharge p probe c s n mid

theorem rankCharge_nonneg {Q : Type} (p : Q → ℝ)
    (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1) (probe : ℝ → Q) (c : ℕ → ℝ) (s : ℝ) :
    ∀ n lo, 0 ≤ rankCharge p probe c s n lo := by
  intro n
  induction n with
  | zero => intro lo; simp [rankCharge]
  | succ n ih =>
    intro lo
    simp only [rankCharge]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hp _).2)) (le_max_left _ _))
      (mul_nonneg (mul_nonneg (by norm_num) (hp _).1) (le_max_left _ _)))
      (ih _)) (ih _)

/-- No independence across cuts is assumed. A comparison contributes only
its signed physical score-distance penalty, not a full-range failure charge. -/
theorem rankTree_weighted_charge {Q : Type} (p : Q → ℝ)
    (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1) (probe : ℝ → Q)
    (c : ℕ → ℝ) (hc : Monotone c) (s : ℝ) :
    ∀ (n lo i : ℕ), lo ≤ i → i < lo+2^n →
      fullRisk p (fun y => |s-y|) n (rankTree probe c n lo)
        ≤ |s-c i|+rankCharge p probe c s n lo := by
  intro n
  induction n with
  | zero =>
    intro lo i hlo hi
    have he : i=lo := by simp at hi; omega
    rw [he]; simp [rankTree,fullRisk,rankCharge]
  | succ n ih =>
    intro lo i hlo hi
    let mid := lo+2^n
    let a := c (mid-1)
    let b := c mid
    let cut := (a+b)/2
    let τL := max 0 (s-cut)
    let τR := max 0 (cut-s)
    have h2 : 0 < 2^n := by positivity
    have hmid : lo < mid := by dsimp [mid]; omega
    have hhi : i < mid+2^n := by dsimp [mid]; rw [pow_succ] at hi; omega
    have hab : a ≤ b := hc (Nat.sub_le _ _)
    have hlower : fullRisk p (fun y => |s-y|) n (rankTree probe c n lo)
      ≤ |s-c i|+2*τL+rankCharge p probe c s n lo := by
      by_cases hiL : i < mid
      · have h := ih lo i hlo hiL
        linarith [le_max_left 0 (s-cut)]
      · have hiR : mid ≤ i := Nat.le_of_not_gt hiL
        have hs : s ≤ cut+τL := by dsimp [τL]; linarith [le_max_right 0 (s-cut)]
        have hh := ih lo (mid-1) (by omega) (by omega)
        have htransfer := absTransferLeft (c i) a b s τL (hc hiR) hab (le_max_left _ _) hs
        change |s-c (mid-1)| ≤ |s-c i|+2*τL at htransfer
        linarith
    have hupper : fullRisk p (fun y => |s-y|) n (rankTree probe c n mid)
      ≤ |s-c i|+2*τR+rankCharge p probe c s n mid := by
      by_cases hiR : mid ≤ i
      · have h := ih mid i hiR hhi
        linarith [le_max_left 0 (cut-s)]
      · have hiL : i < mid := Nat.lt_of_not_ge hiR
        have hs : cut-τR ≤ s := by dsimp [τR]; linarith [le_max_right 0 (cut-s)]
        have hh := ih mid mid le_rfl (by omega)
        have htransfer := absTransferRight (c i) a b s τR (hc (by omega : i ≤ mid-1)) hab (le_max_left _ _) hs
        change |s-c mid| ≤ |s-c i|+2*τR at htransfer
        linarith
    change (1-p (probe cut))*fullRisk p (fun y => |s-y|) n (rankTree probe c n lo)+
      p (probe cut)*fullRisk p (fun y => |s-y|) n (rankTree probe c n mid) ≤
      |s-c i|+ (2*(1-p (probe cut))*τL+2*p (probe cut)*τR+
        rankCharge p probe c s n lo+rankCharge p probe c s n mid)
    have hp0 := (hp (probe cut)).1
    have hp1 := (hp (probe cut)).2
    have hh0 := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hp1)
    have hh1 := mul_le_mul_of_nonneg_left hupper hp0
    have hL := mul_nonneg hp0 (rankCharge_nonneg p hp probe c s n lo)
    have hR := mul_nonneg (sub_nonneg.mpr hp1) (rankCharge_nonneg p hp probe c s n mid)
    linarith [hh0,hh1,hL,hR]

#print axioms rankCharge_nonneg
#print axioms rankTree_weighted_charge
end
end O35Formal

