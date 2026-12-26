import RankSearch
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def graftTree {Q Y Z : Type} (m : ℕ) (f : Y → FullTree Q Z m) :
    (n : ℕ) → FullTree Q Y n → FullTree Q Z (m+n)
  | 0,y => f y
  | n+1,t => (t.1,graftTree m f n t.2.1,graftTree m f n t.2.2)

theorem graftRisk {Q Y Z : Type} (p : Q → ℝ) (l : Z → ℝ)
    (m : ℕ) (f : Y → FullTree Q Z m) :
    ∀ n (t : FullTree Q Y n),
    fullRisk p l (m+n) (graftTree m f n t) =
      fullRisk p (fun y => fullRisk p l m (f y)) n t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih => intro t; simp [graftTree,fullRisk,ih]

theorem fullRisk_const' {Q Y : Type} (p : Q → ℝ) (a : ℝ) :
    ∀ n (t : FullTree Q Y n), fullRisk p (fun _ => a) n t=a := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih => intro t; simp only [fullRisk,ih]; ring

theorem fullRisk_add' {Q Y : Type} (p : Q → ℝ) (l l' : Y → ℝ) :
    ∀ n (t : FullTree Q Y n), fullRisk p (fun y => l y+l' y) n t =
      fullRisk p l n t+fullRisk p l' n t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih => intro t; simp only [fullRisk,ih]; ring

theorem fullRisk_mul' {Q Y : Type} (p : Q → ℝ) (l : Y → ℝ) (a : ℝ) :
    ∀ n (t : FullTree Q Y n), fullRisk p (fun y => a*l y) n t =
      a*fullRisk p l n t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih => intro t; simp only [fullRisk,ih]; ring

def mapFullTree {Q Y Z : Type} (f : Y → Z) : (n : ℕ) → FullTree Q Y n → FullTree Q Z n
  | 0,t => f t
  | n+1,t => (t.1,mapFullTree f n t.2.1,mapFullTree f n t.2.2)

theorem mapFullRisk {Q Y Z : Type} (p : Q → ℝ) (l : Z → ℝ) (f : Y → Z) :
    ∀ n (t : FullTree Q Y n), fullRisk p l n (mapFullTree f n t) =
      fullRisk p (fun y => l (f y)) n t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih => intro t; simp [mapFullTree,fullRisk,ih]

theorem fullRisk_mono' {Q Y : Type} (p : Q → ℝ) (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1)
    (l l' : Y → ℝ) (h : ∀ y, l y ≤ l' y) :
    ∀ n (t : FullTree Q Y n), fullRisk p l n t ≤ fullRisk p l' n t := by
  intro n
  induction n with
  | zero => intro t; exact h t
  | succ n ih =>
    intro t
    exact add_le_add (mul_le_mul_of_nonneg_left (ih t.2.1) (sub_nonneg.mpr (hp t.1).2))
      (mul_le_mul_of_nonneg_left (ih t.2.2) (hp t.1).1)

/-- Execute chosen public coordinate trees on the same persistent world. Each
block has the prescribed depth, and every complete transcript yields all
coordinate reports, which can then be mapped to one physical report. -/
def batchFullTree {Q : Type} (n : ℕ) : (k : ℕ) →
    (Fin k → FullTree Q ℝ n) → FullTree Q (Fin k → ℝ) (n*k)
  | 0,_ => fun i => Fin.elim0 i
  | k+1,t => graftTree (n*k)
      (fun a => mapFullTree (fun y : Fin k → ℝ => Fin.cases a y)
        (n*k) (batchFullTree n k (fun i => t i.succ))) n (t 0)

theorem batchCoordinateRisk {Q : Type} (p : Q → ℝ) (l : ℝ → ℝ) (n : ℕ) :
    ∀ k (t : Fin k → FullTree Q ℝ n) (i : Fin k),
    fullRisk p (fun y : Fin k → ℝ => l (y i)) (n*k) (batchFullTree n k t) =
      fullRisk p l n (t i) := by
  intro k
  induction k with
  | zero => intro t i; exact Fin.elim0 i
  | succ k ih =>
    intro t i
    refine Fin.cases ?_ (fun j => ?_) i
    · change fullRisk p (fun y : Fin (k+1) → ℝ => l (y 0)) (n*k+n) _ = _
      rw [batchFullTree,graftRisk]
      simp only [mapFullRisk,Fin.cases_zero,fullRisk_const']
    · change fullRisk p (fun y : Fin (k+1) → ℝ => l (y j.succ)) (n*k+n) _ = _
      rw [batchFullTree,graftRisk]
      simp only [mapFullRisk,Fin.cases_succ,ih,fullRisk_const']

theorem fullRisk_sum' {Q Y I : Type} (p : Q → ℝ) (l : I → Y → ℝ)
    (S : Finset I) (n : ℕ) (t : FullTree Q Y n) :
    fullRisk p (fun y => ∑ i ∈ S, l i y) n t =
      ∑ i ∈ S, fullRisk p (l i) n t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fullRisk_const']
  | insert a S ha ih => simp only [Finset.sum_insert ha,fullRisk_add',ih]

#print axioms graftRisk
#print axioms fullRisk_const'
#print axioms fullRisk_add'
#print axioms fullRisk_mul'
#print axioms mapFullRisk
#print axioms fullRisk_mono'
#print axioms batchCoordinateRisk
#print axioms fullRisk_sum'
end
end O35Formal

