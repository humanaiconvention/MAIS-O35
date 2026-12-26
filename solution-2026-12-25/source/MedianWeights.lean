import BlockDrift
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

abbrev SearchWeights := {w : ℕ → ℝ // ∀ j, 0  <  w j}

def cumulativeWeight (w : SearchWeights) (m : ℕ) : ℝ := ∑ j ∈ range m, w.val j

theorem cumulativeWeight_nonneg (w : SearchWeights) (m : ℕ) :
    0  ≤  cumulativeWeight w m := Finset.sum_nonneg (fun j _ => (w.property j).le)

theorem cumulativeWeight_succ (w : SearchWeights) (m : ℕ) :
    cumulativeWeight w (m+1)=cumulativeWeight w m+w.val m := by
  unfold cumulativeWeight
  rw [Finset.sum_range_succ]

theorem cumulativeWeight_pos (w : SearchWeights) (M : ℕ) (hM : 0  <  M) :
    0  <  cumulativeWeight w M := by
  cases M with
  | zero => omega
  | succ M => rw [cumulativeWeight_succ]; linarith [cumulativeWeight_nonneg w M,w.property M]

theorem weightMedian_exists (w : SearchWeights) (M : ℕ) (hM : 0  <  M) :
    ∃ m, cumulativeWeight w M  ≤  2*cumulativeWeight w (m+1) := by
  refine ⟨M-1,?_⟩
  rw [show M-1+1=M by omega]
  linarith [cumulativeWeight_pos w M hM]

/-- The two adjacent thresholds at a weighted median separate at least half
the wrong mass under the true comparison outcomes. -/
def weightMedian (w : SearchWeights) (M : ℕ) (hM : 0  <  M) : ℕ :=
  Nat.find (weightMedian_exists w M hM)

theorem weightMedian_properties (w : SearchWeights) (M : ℕ) (hM : 0  <  M) :
    let m := weightMedian w M hM
    m < M ∧ 2*cumulativeWeight w m  ≤  cumulativeWeight w M ∧
      cumulativeWeight w M  ≤  2*cumulativeWeight w (m+1) := by
  let m := weightMedian w M hM
  have hM' : cumulativeWeight w M  ≤  2*cumulativeWeight w ((M-1)+1) := by
    rw [show M-1+1=M by omega]
    linarith [cumulativeWeight_pos w M hM]
  have hm := Nat.find_min' (weightMedian_exists w M hM) hM'
  change m ≤ M-1 at hm
  have hm2 := Nat.find_spec (weightMedian_exists w M hM)
  change cumulativeWeight w M  ≤  2*cumulativeWeight w (m+1) at hm2
  refine ⟨by omega,?_,hm2⟩
  by_cases h0 : m=0
  · change 2*cumulativeWeight w m ≤ cumulativeWeight w M
    rw [h0]
    simpa [cumulativeWeight] using cumulativeWeight_nonneg w M
  · have hlt : m-1 < m := by omega
    have hprev := Nat.find_min (weightMedian_exists w M hM) hlt
    change ¬ cumulativeWeight w M  ≤  2*cumulativeWeight w (m-1+1) at hprev
    rw [show m-1+1=m by omega] at hprev
    linarith

def comparatorTruth (i k : ℕ) : Bool := decide (k ≤ i)
def weightDiscount (i k : ℕ) (b : Bool) : ℝ :=
  if comparatorTruth i k = b then 1 else 1/2

theorem weightDiscount_bounds (i k : ℕ) (b : Bool) :
    1/2  ≤  weightDiscount i k b ∧ weightDiscount i k b  ≤  1 := by
  unfold weightDiscount
  split <;> norm_num

def updateMedianWeights (w : SearchWeights) (k : ℕ) (a b : Bool) : SearchWeights :=
  ⟨fun j => w.val j*weightDiscount j k a*weightDiscount j (k+1) b,
    fun j => mul_pos (mul_pos (w.property j) ((by norm_num : (0:ℝ) < 1/2).trans_le (weightDiscount_bounds j k a).1))
      ((by norm_num : (0:ℝ) < 1/2).trans_le (weightDiscount_bounds j (k+1) b).1)⟩

theorem medianWeights_bounds (w : SearchWeights) (k : ℕ) (a b : Bool) (j : ℕ) :
    w.val j/4  ≤  (updateMedianWeights w k a b).val j ∧
      (updateMedianWeights w k a b).val j  ≤  w.val j := by
  have h1 := weightDiscount_bounds j k a
  have h2 := weightDiscount_bounds j (k+1) b
  have hw := w.property j
  change w.val j/4  ≤  w.val j*weightDiscount j k a*weightDiscount j (k+1) b ∧
    w.val j*weightDiscount j k a*weightDiscount j (k+1) b  ≤  w.val j
  constructor
  · calc
      _ = w.val j*(1/2)*(1/2) := by ring
      _  ≤  _ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1.1 hw.le) h2.1 (by positivity)
        exact mul_nonneg hw.le (by linarith [h1.1])
  · calc
      _  ≤  w.val j*1*1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1.2 hw.le) h2.2 (by linarith [h2.1]) (mul_nonneg hw.le (by norm_num))
      _ = _ := by ring

theorem medianWeights_true (w : SearchWeights) (k i : ℕ) :
    (updateMedianWeights w k (comparatorTruth i k) (comparatorTruth i (k+1))).val i = w.val i := by
  simp [updateMedianWeights,weightDiscount]

theorem medianWeights_sep_left (w : SearchWeights) (k i j : ℕ) (hi : i < k) (hj : k ≤ j) :
    (updateMedianWeights w k (comparatorTruth i k) (comparatorTruth i (k+1))).val j  ≤  w.val j/2 := by
  have h : weightDiscount j k (comparatorTruth i k)=1/2 := by
    simp [weightDiscount,comparatorTruth,show ¬k ≤ i by omega,hj]
  change w.val j*weightDiscount j k (comparatorTruth i k)*weightDiscount j (k+1) (comparatorTruth i (k+1)) ≤ _
  rw [h]
  have hh := mul_le_mul_of_nonneg_left (weightDiscount_bounds j (k+1) (comparatorTruth i (k+1))).2
    (mul_nonneg (w.property j).le (by norm_num : (0:ℝ)≤1/2))
  linarith

theorem medianWeights_sep_right (w : SearchWeights) (k i j : ℕ) (hi : k < i) (hj : j ≤ k) :
    (updateMedianWeights w k (comparatorTruth i k) (comparatorTruth i (k+1))).val j  ≤  w.val j/2 := by
  have h : weightDiscount j (k+1) (comparatorTruth i (k+1))=1/2 := by
    simp [weightDiscount,comparatorTruth,show k+1 ≤ i by omega,show ¬ k+1 ≤ j by omega]
  change w.val j*weightDiscount j k (comparatorTruth i k)*weightDiscount j (k+1) (comparatorTruth i (k+1)) ≤ _
  rw [h]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weightDiscount_bounds j k (comparatorTruth i k)).2
    (w.property j).le) (by norm_num : (0:ℝ) ≤ 1/2)
  linarith

theorem medianWeights_sep_same (w : SearchWeights) (k j : ℕ) (hj : j≠k) :
    (updateMedianWeights w k (comparatorTruth k k) (comparatorTruth k (k+1))).val j  ≤  w.val j/2 := by
  by_cases hjl : j < k
  · have h : weightDiscount j k (comparatorTruth k k)=1/2 := by
      simp [weightDiscount,comparatorTruth,show ¬ k ≤ j by omega]
    change w.val j*weightDiscount j k (comparatorTruth k k)*weightDiscount j (k+1) (comparatorTruth k (k+1)) ≤ _
    rw [h]
    have hh := mul_le_mul_of_nonneg_left (weightDiscount_bounds j (k+1) (comparatorTruth k (k+1))).2
      (mul_nonneg (w.property j).le (by norm_num : (0:ℝ)≤1/2))
    linarith
  · have hjr : k < j := by omega
    have h : weightDiscount j (k+1) (comparatorTruth k (k+1))=1/2 := by
      simp [weightDiscount,comparatorTruth,show k+1 ≤ j by omega]
    change w.val j*weightDiscount j k (comparatorTruth k k)*weightDiscount j (k+1) (comparatorTruth k (k+1)) ≤ _
    rw [h]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weightDiscount_bounds j k (comparatorTruth k k)).2
      (w.property j).le) (by norm_num : (0:ℝ) ≤ 1/2)
    linarith

#print axioms weightMedian_properties
#print axioms medianWeights_bounds
#print axioms medianWeights_true
#print axioms medianWeights_sep_left
#print axioms medianWeights_sep_right
#print axioms medianWeights_sep_same
end
end O35Formal

