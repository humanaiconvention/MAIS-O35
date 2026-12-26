import MedianWeights
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def wrongWeight (w : SearchWeights) (M i : ℕ) : ℝ :=
  (∑ j ∈ (range M).erase i,w.val j)/w.val i

theorem wrongWeight_nonneg (w : SearchWeights) (M i : ℕ) : 0  ≤  wrongWeight w M i := by
  unfold wrongWeight
  exact div_nonneg (Finset.sum_nonneg (fun j _ => (w.property j).le)) (w.property i).le

theorem wrongWeight_eq_total (w : SearchWeights) (M i : ℕ) (hi : i < M) :
    wrongWeight w M i=(cumulativeWeight w M-w.val i)/w.val i := by
  unfold wrongWeight cumulativeWeight
  have h := Finset.sum_erase_add (range M) w.val (Finset.mem_range.mpr hi)
  rw [show ∑ j ∈ (range M).erase i,w.val j=∑ j ∈ range M,w.val j-w.val i by linarith]

theorem cumulativeWeight_split (w : SearchWeights) (k M : ℕ) (hk : k ≤ M) :
    cumulativeWeight w M=cumulativeWeight w k+∑ j ∈ Ico k M,w.val j := by
  have h := Finset.sum_Ico_consecutive w.val (Nat.zero_le k) hk
  simpa [cumulativeWeight,Nat.Ico_zero_eq_range] using h.symm

theorem wrongWeight_bad (w : SearchWeights) (M i k : ℕ) (a b : Bool) :
    wrongWeight (updateMedianWeights w k a b) M i  ≤  4*wrongWeight w M i := by
  let w' := updateMedianWeights w k a b
  have hS : (∑ j ∈ (range M).erase i,w'.val j) ≤ ∑ j ∈ (range M).erase i,w.val j :=
    Finset.sum_le_sum (fun j _ => (medianWeights_bounds w k a b j).2)
  have hD := (medianWeights_bounds w k a b i).1
  have hp : 0 < w'.val i := w'.property i
  have hw : 0 < w.val i := w.property i
  unfold wrongWeight
  change (∑ j ∈ (range M).erase i,w'.val j)/w'.val i  ≤  4*((∑ j ∈ (range M).erase i,w.val j)/w.val i)
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ hp hw).2
  have h1 := mul_le_mul_of_nonneg_right hS hw.le
  have h2 := mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*(∑ j ∈ (range M).erase i,w.val j) by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => (w.property j).le)))
  nlinarith

theorem wrongWeight_good (w : SearchWeights) (M i : ℕ) (hi : i < M) (hM : 0 < M) :
    let k := weightMedian w M hM
    wrongWeight (updateMedianWeights w k (comparatorTruth i k) (comparatorTruth i (k+1))) M i
       ≤  (3/4)*wrongWeight w M i := by
  let k := weightMedian w M hM
  let w' := updateMedianWeights w k (comparatorTruth i k) (comparatorTruth i (k+1))
  have hmed := weightMedian_properties w M hM
  change k < M ∧ 2*cumulativeWeight w k ≤ cumulativeWeight w M ∧ cumulativeWeight w M ≤ 2*cumulativeWeight w (k+1) at hmed
  have hw : 0 < w.val i := w.property i
  have htrue : w'.val i=w.val i := medianWeights_true w k i
  change wrongWeight w' M i ≤ (3/4)*wrongWeight w M i
  by_cases hleft : i < k
  · have hL : cumulativeWeight w' k ≤ cumulativeWeight w k := by
      unfold cumulativeWeight
      exact Finset.sum_le_sum (fun j _ => (medianWeights_bounds w k _ _ j).2)
    have hR : (∑ j ∈ Ico k M,w'.val j) ≤ (1/2)*(∑ j ∈ Ico k M,w.val j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have h := medianWeights_sep_left w k i j hleft (Finset.mem_Ico.mp hj).1
      change w'.val j ≤ _ at h
      linarith
    have hs1 := cumulativeWeight_split w k M hmed.1.le
    have hs2 := cumulativeWeight_split w' k M hmed.1.le
    have ht : cumulativeWeight w' M ≤ (3/4)*cumulativeWeight w M := by
      linarith [hmed.2.1,hL,hR,hs1,hs2]
    rw [wrongWeight_eq_total w' M i hi,wrongWeight_eq_total w M i hi,htrue,←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hw).2
    linarith
  · by_cases hright : k < i
    · have hL : cumulativeWeight w' (k+1) ≤ (1/2)*cumulativeWeight w (k+1) := by
        unfold cumulativeWeight
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        have h := medianWeights_sep_right w k i j hright (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        change w'.val j ≤ _ at h
        linarith
      have hR : (∑ j ∈ Ico (k+1) M,w'.val j) ≤ ∑ j ∈ Ico (k+1) M,w.val j :=
        Finset.sum_le_sum (fun j _ => (medianWeights_bounds w k _ _ j).2)
      have hs1 := cumulativeWeight_split w (k+1) M (by omega)
      have hs2 := cumulativeWeight_split w' (k+1) M (by omega)
      have ht : cumulativeWeight w' M ≤ (3/4)*cumulativeWeight w M := by
        linarith [hmed.2.2,hL,hR,hs1,hs2]
      rw [wrongWeight_eq_total w' M i hi,wrongWeight_eq_total w M i hi,htrue,←mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hw).2
      linarith
    · have heq : i=k := by omega
      have hS : (∑ j ∈ (range M).erase i,w'.val j) ≤ (1/2)*(∑ j ∈ (range M).erase i,w.val j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        have h := medianWeights_sep_same w k j (by rw [←heq]; exact (Finset.mem_erase.mp hj).1)
        have hh' : w'.val j ≤ w.val j/2 := by simpa [w',heq] using h
        linarith
      unfold wrongWeight
      change (∑ j ∈ (range M).erase i,w'.val j)/w'.val i ≤ _
      rw [htrue,←mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hw).2
      linarith [Finset.sum_nonneg (s := (range M).erase i) (f := w.val) (fun j _ => (w.property j).le)]

#print axioms wrongWeight_bad
#print axioms wrongWeight_good
end
end O35Formal

