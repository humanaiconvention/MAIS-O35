import NativePolicy

namespace O35Formal
noncomputable section

def firstLeaf {Q Y : Type} : Tree Q Y → Y
  | .leaf y => y
  | .read _ a _ => firstLeaf a

def idleTree {Q Y : Type} (idle : Q) (y : Y) : (n : ℕ) → FullTree Q Y n
  | 0 => y
  | n+1 => (idle, idleTree idle y n, idleTree idle y n)

def padTree {Q Y : Type} (idle : Q) : (n : ℕ) → Tree Q Y → FullTree Q Y n
  | 0,t => firstLeaf t
  | n+1,.leaf y => idleTree idle y (n+1)
  | n+1,.read q a b => (q, padTree idle n a, padTree idle n b)

theorem fullIdleRisk {Q Y : Type} (p : Q → ℝ) (l : Y → ℝ) (idle : Q) (y : Y) :
    ∀ n, fullRisk p l n (idleTree idle y n) = l y := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [idleTree,fullRisk,ih]; ring

theorem fairIdleCost {Q Y : Type} (c : Q → ℝ) (idle : Q) (h : c idle=0) (y : Y) :
    ∀ n, fairCost c n (idleTree idle y n) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [idleTree,fairCost,ih,h]

theorem padRisk {Q Y : Type} (p : Q → ℝ) (l : Y → ℝ) (idle : Q) :
    ∀ n (t : Tree Q Y), depth t ≤ n → fullRisk p l n (padTree idle n t) = risk p l t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | leaf y => rfl
    | read q a b => simp [depth] at ht
  | succ n ih =>
    intro t ht
    cases t with
    | leaf y => exact fullIdleRisk p l idle y (n+1)
    | read q a b =>
      have ha : depth a ≤ n := by simp [depth] at ht; omega
      have hb : depth b ≤ n := by simp [depth] at ht; omega
      simp [padTree,fullRisk,risk,ih a ha,ih b hb]

theorem padFairCost {Q Y : Type} (c : Q → ℝ) (idle : Q) (h : c idle=0) :
    ∀ n (t : Tree Q Y), depth t ≤ n →
      fairCost c n (padTree idle n t) = pricedRisk (fun _ => 1/2) (fun _ => 0) c t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | leaf y => rfl
    | read q a b => simp [depth] at ht
  | succ n ih =>
    intro t ht
    cases t with
    | leaf y => exact fairIdleCost c idle h y (n+1)
    | read q a b =>
      have ha : depth a ≤ n := by simp [depth] at ht; omega
      have hb : depth b ≤ n := by simp [depth] at ht; omega
      simp only [padTree,fairCost,pricedRisk,ih a ha,ih b hb]
      ring

theorem pricedRisk_zero_price {Q Y : Type} (p : Q → ℝ) (l : Y → ℝ) (t : Tree Q Y) :
    pricedRisk p l (fun _ => 0) t = risk p l t := by
  induction t with
  | leaf y => rfl
  | read q a b ha hb => simp [pricedRisk,risk,ha,hb]

#print axioms fullIdleRisk
#print axioms fairIdleCost
#print axioms padRisk
#print axioms padFairCost
#print axioms pricedRisk_zero_price
end
end O35Formal

