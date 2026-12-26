import OuterLower
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem native_packing_lower_strong {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0≤lam) (hδ : 0≤δ) (hz : 0≤ζ ∧ ζ<1/2)
    (M n : ℕ) (hM : 0<M) (m : Fin M→Model)
    (hm : ∀ i,m i∈K ∧ admissible lam (m i)) (r ε : ℝ) (hr : 0<r) (he : ε≤r/4)
    (hpack : ∀ i j,i≠j → 2*r≤nativeModelDistance (m i) (m j))
    (hf : nativeFeasible lam δ ζ u K ε n) :
    (9/16:ℝ)*(M:ℝ)≤(1+(1-2*ζ)^2)^n := by
  classical
  let w := fun i => optimalWorld (ζ:=ζ) (u:=u) hδ (m i) (hm i).1 (hm i).2
  let B := ζ^2+(1-ζ)^2
  have hB : 0≤B := by dsimp [B]; positivity
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hpoint (t : NativePurePolicy n) :
      r*((M:ℝ)-Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n))≤∑ i,nativeFullRisk (w i) n t := by
    let P := fun (z : Fin M × (Fin n→Bool)) => adaptiveProb (nativeLabelMean (w z.1)) n t z.2
    let good := fun (z : Fin M × (Fin n→Bool)) =>
      if nativeReportLoss (m z.1) (adaptiveReport n t z.2)<r then (1:ℝ) else 0
    have hP : ∀ z,0≤P z := fun z => adaptiveProb_nonneg _ (nativeLabelMean_bounds (w z.1) hz) n t z.2
    have hgood_sq : ∀ z,good z^2=good z := by intro z; unfold good; split <;> norm_num
    have hgoodSum : ∀ b : Fin n→Bool,(∑ i : Fin M,good (i,b))≤1 := by
      intro b
      by_cases h : ∃ i,nativeReportLoss (m i) (adaptiveReport n t b)<r
      · obtain ⟨i,hi⟩ := h
        rw [Finset.sum_eq_single i]
        · simp [good,hi]
        · intro j _ hji
          have hn : ¬nativeReportLoss (m j) (adaptiveReport n t b)<r := by
            intro hj
            have htri := nativeModelDistance_report_triangle (m i) (m j) (reportOf (adaptiveReport n t b))
              (admissible_truth lam (m i) hlam (hm i).2) (admissible_truth lam (m j) hlam (hm j).2)
            have h0 := hpack i j (Ne.symm hji)
            change _≤nativeReportLoss (m i) (adaptiveReport n t b)+nativeReportLoss (m j) (adaptiveReport n t b) at htri
            linarith
          simp [good,hn]
        · simp
      · have hz0 : ∀ i,good (i,b)=0 := by
          intro i; exact if_neg (fun hi => h ⟨i,hi⟩)
        simp [hz0]
    have hcount : ∑ z,good z^2≤(2:ℝ)^n := by
      simp_rw [hgood_sq]
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Fin n→Bool,(1:ℝ) := Finset.sum_le_sum (fun b _ => hgoodSum b)
        _ = _ := by simp [Fintype.card_fun]
    have h2 : ∑ z,P z^2≤(M:ℝ)*B^n := by
      rw [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ _ : Fin M,B^n := Finset.sum_le_sum (fun i _ =>
          adaptiveSecondMoment _ B hB (optimal_second_read hδ hz (m i) (hm i).1 (hm i).2) n t)
        _ = _ := by simp
    let success := ∑ z,P z*good z
    have hs0 : 0≤success := Finset.sum_nonneg (fun z _ => mul_nonneg (hP z) (by unfold good; split <;> norm_num))
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin M × (Fin n→Bool))) P good
    have hs2 : success^2≤(M:ℝ)*(1+(1-2*ζ)^2)^n := by
      have hh := hCS.trans (mul_le_mul h2 hcount (Finset.sum_nonneg (fun z _ => sq_nonneg _))
        (mul_nonneg hM'.le (pow_nonneg hB _)))
      have hb : 2*B=1+(1-2*ζ)^2 := by dsimp [B]; ring
      rw [← hb,mul_pow]
      simpa [success,mul_assoc,mul_comm,mul_left_comm] using hh
    have hsucc : success≤Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n) := by
      exact (Real.le_sqrt hs0 (by positivity)).2 hs2
    have hsum : r*((M:ℝ)-success)≤∑ i,nativeFullRisk (w i) n t := by
      have hprob : ∑ z,P z=(M:ℝ) := by
        rw [Fintype.sum_prod_type]
        unfold P
        simp_rw [adaptiveProb_sum]
        simp
      have heq : r*((M:ℝ)-success)=∑ z,r*(P z*(1-good z)) := by
        rw [← hprob]
        unfold success
        rw [mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro z _; ring
      rw [heq,Fintype.sum_prod_type]
      simp_rw [nativeFullRisk,adaptiveRisk_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro b _
      unfold good
      split
      · simp; exact mul_nonneg (hP (i,b)) (physicalLoss_nonneg (m i) (reportOf (adaptiveReport n t b)))
      · rename_i hn
        have h := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (hP (i,b))
        dsimp [P,w,optimalWorld] at *
        nlinarith
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hsucc _) hr.le).trans hsum
  obtain ⟨μ,hμ⟩ := hf
  let P : Measure (NativePurePolicy n) := μ
  have hI : ∀ i,Integrable (nativeFullRisk (w i) n) P := by
    intro i
    apply Integrable.of_bound (nativeFullRisk_continuous (w i) n).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds (w i) hlam hz n t).1]
    exact (nativeFullRisk_bounds (w i) hlam hz n t).2
  have hi := integral_mono (integrable_const (r*((M:ℝ)-Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n))))
    (integrable_finsetSum _ (fun i _ => hI i)) hpoint
  rw [integral_finsetSum _ (fun i _ => hI i)] at hi
  have hh : r*((M:ℝ)-Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n))≤∑ i,nativeExpectedRisk (w i) n μ := by
    simpa [P,nativeExpectedRisk] using hi
  have hsum : (∑ i,nativeExpectedRisk (w i) n μ)≤(M:ℝ)*ε := by
    calc
      _ ≤ ∑ _ : Fin M,ε := Finset.sum_le_sum (fun i _ => hμ (w i))
      _ = _ := by simp
  have hhalf : (3/4:ℝ)*(M:ℝ)≤Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n) := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left he hM'.le,mul_pos hr (sub_pos.mpr h)]
  have hs : ((3/4:ℝ)*(M:ℝ))^2≤(M:ℝ)*(1+(1-2*ζ)^2)^n := (Real.le_sqrt (by positivity) (by positivity)).1 hhalf
  apply (le_of_mul_le_mul_left ?_ hM')
  nlinarith [hs]


#print axioms native_packing_lower_strong
end
end O35Formal

