import BatchTree
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def median3 (x y z : ℝ) : ℝ := max (min x y) (min (max x y) z)

theorem median3_between (x y z : ℝ) :
    (min x y ≤ median3 x y z ∧ median3 x y z ≤ max x y) ∧
    (min x z ≤ median3 x y z ∧ median3 x y z ≤ max x z) ∧
    (min y z ≤ median3 x y z ∧ median3 x y z ≤ max y z) := by
  unfold median3
  constructor
  · exact ⟨le_max_left _ _,max_le (min_le_max) (min_le_left _ _)⟩
  constructor
  · constructor
    · apply le_max_of_le_right
      exact le_min ((min_le_left x z).trans (le_max_left x y)) (min_le_right x z)
    · apply max_le
      · exact (min_le_left x y).trans (le_max_left x z)
      · exact (min_le_right (max x y) z).trans (le_max_right x z)
  · constructor
    · apply le_max_of_le_right
      exact le_min ((min_le_left y z).trans (le_max_right x y)) (min_le_right y z)
    · apply max_le
      · exact (min_le_right x y).trans (le_max_left y z)
      · exact (min_le_right (max x y) z).trans (le_max_right y z)

theorem abs_between_sum (s x y z : ℝ) (h : min x y ≤ z ∧ z ≤ max x y) :
    |s-z| ≤ |s-x|+|s-y| := by
  have hx := abs_nonneg (s-x)
  have hy := abs_nonneg (s-y)
  have h1 := abs_le.mp (le_refl |s-x|)
  have h2 := abs_le.mp (le_refl |s-y|)
  apply abs_le.mpr
  constructor
  · have hh : z ≤ s+|s-x|+|s-y| := h.2.trans (max_le (by linarith [h1.1]) (by linarith [h2.1]))
    linarith
  · have hh : s-(|s-x|+|s-y|) ≤ z := (le_min (by linarith [h1.2]) (by linarith [h2.2])).trans h.1
    linarith

def medianVector (x : Fin 3 → ℝ) : ℝ := median3 (x 0) (x 1) (x 2)

theorem medianVector_pair_loss (s : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) (hne : i≠j) :
    |s-medianVector x| ≤ |s-x i|+|s-x j| := by
  have h := median3_between (x 0) (x 1) (x 2)
  unfold medianVector
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact abs_between_sum _ _ _ _ h.1
  · exact abs_between_sum _ _ _ _ h.2.1
  · rw [add_comm]; exact abs_between_sum _ _ _ _ h.1
  · exact abs_between_sum _ _ _ _ h.2.2
  · rw [add_comm]; exact abs_between_sum _ _ _ _ h.2.1
  · rw [add_comm]; exact abs_between_sum _ _ _ _ h.2.2

/-- Actual one-coordinate report from three fixed adaptive trees. Only two
need to meet their expected-loss guarantee. No oracle says which two. -/
theorem medianBatch_risk {Q : Type} (p : Q → ℝ) (hp : ∀ q,0 ≤ p q ∧ p q ≤ 1)
    (n : ℕ) (tree : Fin 3 → FullTree Q ℝ n) (s : ℝ) (i j : Fin 3) (hne : i≠j) :
    fullRisk p (fun y => |s-y|) (n*3) (mapFullTree medianVector (n*3) (batchFullTree n 3 tree))
       ≤  fullRisk p (fun y => |s-y|) n (tree i)+fullRisk p (fun y => |s-y|) n (tree j) := by
  rw [mapFullRisk]
  have h := fullRisk_mono' p hp _ _ (fun x => medianVector_pair_loss s x i j hne) (n*3) (batchFullTree n 3 tree)
  rw [fullRisk_add',batchCoordinateRisk p (fun y => |s-y|) n 3 tree i,batchCoordinateRisk p (fun y => |s-y|) n 3 tree j] at h
  exact h

#print axioms median3_between
#print axioms medianVector_pair_loss
#print axioms medianBatch_risk
end
end O35Formal

