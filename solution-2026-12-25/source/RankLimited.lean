import RankChargeSum
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- A full depth-n tree for any nonempty prefix of up to 2^n public ordered
centers. When an interval fits entirely in the left child, an idle bit pads
depth without creating any statistical cut or repeated endpoint charge. -/
def rankTreeLimited {Q : Type} (idle : Q) (probe : ℝ → Q) (c : ℕ → ℝ) :
    (n lo hi : ℕ) → FullTree Q ℝ n
  | 0,lo,_ => c lo
  | n+1,lo,hi =>
    let mid := lo+2^n
    (if hi ≤ mid then idle else probe ((c (mid-1)+c mid)/2),
      rankTreeLimited idle probe c n lo (min hi mid),
      if hi ≤ mid then rankTreeLimited idle probe c n lo hi else rankTreeLimited idle probe c n mid hi)

def localRankCharge {Q : Type} (p : Q → ℝ) (probe : ℝ → Q)
    (c : ℕ → ℝ) (s : ℝ) (lo hi : ℕ) : ℝ :=
    ∑ j ∈ Finset.Ico lo (hi-1),
      let a := (c j+c (j+1))/2
      2*(1-p (probe a))*max 0 (s-a)+2*p (probe a)*max 0 (a-s)

theorem localRankCharge_nonneg {Q : Type} (p : Q → ℝ)
    (hp : ∀ q, 0  ≤  p q ∧ p q  ≤  1) (probe : ℝ → Q) (c : ℕ → ℝ) (s : ℝ) (lo hi : ℕ) :
    0  ≤  localRankCharge p probe c s lo hi := by
  unfold localRankCharge
  apply Finset.sum_nonneg
  intro j hj
  exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hp _).2)) (le_max_left _ _))
      (mul_nonneg (mul_nonneg (by norm_num) (hp _).1) (le_max_left _ _))

theorem localRankCharge_split {Q : Type} (p : Q → ℝ) (probe : ℝ → Q)
    (c : ℕ → ℝ) (s : ℝ) (lo mid hi : ℕ) (hl : lo < mid) (hr : mid < hi) :
    localRankCharge p probe c s lo hi =
      let a := (c (mid-1)+c mid)/2
      2*(1-p (probe a))*max 0 (s-a)+2*p (probe a)*max 0 (a-s)+
      localRankCharge p probe c s lo mid+localRankCharge p probe c s mid hi := by
  let f := fun j : ℕ =>
    let a := (c j+c (j+1))/2
    2*(1-p (probe a))*max 0 (s-a)+2*p (probe a)*max 0 (a-s)
  have h1 : mid-1+1=mid := by omega
  have hsum := Finset.sum_Ico_succ_top (show lo ≤ mid-1 by omega) f
  rw [h1] at hsum
  have hcon := Finset.sum_Ico_consecutive f (show lo ≤ mid by omega) (show mid ≤ hi-1 by omega)
  change (∑ j ∈ Finset.Ico lo (hi-1), f j)=
    2*(1-p (probe ((c (mid-1)+c mid)/2)))*max 0 (s-(c (mid-1)+c mid)/2)+
    2*p (probe ((c (mid-1)+c mid)/2))*max 0 ((c (mid-1)+c mid)/2-s)+
    (∑ j ∈ Finset.Ico lo (mid-1), f j)+(∑ j ∈ Finset.Ico mid (hi-1), f j)
  rw [←hcon,hsum]
  dsimp [f]
  rw [h1]
  ring

theorem rankTreeLimited_weighted_charge {Q : Type} (p : Q → ℝ)
    (hp : ∀ q, 0  ≤  p q ∧ p q  ≤  1) (idle : Q) (probe : ℝ → Q)
    (c : ℕ → ℝ) (hc : Monotone c) (s : ℝ) :
    ∀ (n lo hi i : ℕ), lo ≤ i → i < hi → hi ≤ lo+2^n →
      fullRisk p (fun y => |s-y|) n (rankTreeLimited idle probe c n lo hi)
         ≤  |s-c i|+localRankCharge p probe c s lo hi := by
  intro n
  induction n with
  | zero =>
    intro lo hi i hlo hii hhi
    have he : i=lo := by simp at hhi; omega
    rw [he]
    simp only [rankTreeLimited,fullRisk]
    linarith [localRankCharge_nonneg p hp probe c s lo hi]
  | succ n ih =>
    intro lo hi i hlo hii hhi
    let mid := lo+2^n
    have h2 : 0 < 2^n := by positivity
    have hmid : lo < mid := by dsimp [mid]; omega
    by_cases hsmall : hi ≤ mid
    · have hh := ih lo hi i hlo hii hsmall
      simp only [rankTreeLimited,fullRisk,if_pos (show hi ≤ lo+2^n from hsmall),min_eq_left (show hi ≤ lo+2^n from hsmall)]
      nlinarith [hh]
    · have hbig : mid < hi := lt_of_not_ge hsmall
      let a := c (mid-1)
      let b := c mid
      let cut := (a+b)/2
      let τL := max 0 (s-cut)
      let τR := max 0 (cut-s)
      have hhhi : hi ≤ mid+2^n := by dsimp [mid]; rw [pow_succ] at hhi; omega
      have hab : a ≤ b := hc (Nat.sub_le _ _)
      have hlower : fullRisk p (fun y => |s-y|) n (rankTreeLimited idle probe c n lo mid)
         ≤  |s-c i|+2*τL+localRankCharge p probe c s lo mid := by
        by_cases hiL : i < mid
        · have h := ih lo mid i hlo hiL (by rfl)
          linarith [le_max_left 0 (s-cut)]
        · have hiR : mid ≤ i := Nat.le_of_not_gt hiL
          have hs : s ≤ cut+τL := by dsimp [τL]; linarith [le_max_right 0 (s-cut)]
          have hh := ih lo mid (mid-1) (by omega) (by omega) (by rfl)
          have htransfer := absTransferLeft (c i) a b s τL (hc hiR) hab (le_max_left _ _) hs
          change |s-c (mid-1)| ≤ |s-c i|+2*τL at htransfer
          linarith
      have hupper : fullRisk p (fun y => |s-y|) n (rankTreeLimited idle probe c n mid hi)
         ≤  |s-c i|+2*τR+localRankCharge p probe c s mid hi := by
        by_cases hiR : mid ≤ i
        · have h := ih mid hi i hiR hii hhhi
          linarith [le_max_left 0 (cut-s)]
        · have hiL : i < mid := Nat.lt_of_not_ge hiR
          have hs : cut-τR ≤ s := by dsimp [τR]; linarith [le_max_right 0 (cut-s)]
          have hh := ih mid hi mid le_rfl hbig hhhi
          have htransfer := absTransferRight (c i) a b s τR (hc (by omega : i ≤ mid-1)) hab (le_max_left _ _) hs
          change |s-c mid| ≤ |s-c i|+2*τR at htransfer
          linarith
      simp only [rankTreeLimited,fullRisk,if_neg (show ¬hi ≤ lo+2^n from hsmall),min_eq_right (show lo+2^n ≤ hi from hbig.le)]
      change (1-p (probe cut))*fullRisk p (fun y => |s-y|) n (rankTreeLimited idle probe c n lo mid)+
        p (probe cut)*fullRisk p (fun y => |s-y|) n (rankTreeLimited idle probe c n mid hi)  ≤ 
        |s-c i|+localRankCharge p probe c s lo hi
      rw [localRankCharge_split p probe c s lo mid hi hmid hbig]
      change _  ≤  |s-c i|+(2*(1-p (probe cut))*τL+2*p (probe cut)*τR+
        localRankCharge p probe c s lo mid+localRankCharge p probe c s mid hi)
      have hp0 := (hp (probe cut)).1
      have hp1 := (hp (probe cut)).2
      have hh0 := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hp1)
      have hh1 := mul_le_mul_of_nonneg_left hupper hp0
      have hL := mul_nonneg hp0 (localRankCharge_nonneg p hp probe c s lo mid)
      have hR := mul_nonneg (sub_nonneg.mpr hp1) (localRankCharge_nonneg p hp probe c s mid hi)
      linarith [hh0,hh1,hL,hR]

#print axioms localRankCharge_split
#print axioms rankTreeLimited_weighted_charge
end
end O35Formal

