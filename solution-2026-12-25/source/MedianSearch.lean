import MedianRatio
import BlockDrift
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def medianBlock {Q : Type} (probe : ℕ → Q) (M : ℕ) (hM : 0 < M)
    (w : SearchWeights) : FullTree Q SearchWeights 2 :=
  let k := weightMedian w M hM
  (probe k,(probe (k+1),updateMedianWeights w k false false,updateMedianWeights w k false true),
    (probe (k+1),updateMedianWeights w k true false,updateMedianWeights w k true true))

theorem medianBlock_moment {Q : Type} (p : Q → ℝ) (hp : ∀ q,0 ≤ p q ∧ p q ≤ 1)
    (probe : ℕ → Q) (M i : ℕ) (hi : i < M) (hM : 0 < M)
    (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1/2)
    (hquery : ∀ j ≤ M, 1-r  ≤  bitMass (p (probe j)) (comparatorTruth i j))
    (l : ℕ) (w : SearchWeights) :
    fullRisk p (fun y => wrongWeight y M i ^ l) 2 (medianBlock probe M hM w)
       ≤  ((1-2*r)*(3/4:ℝ)^l+2*r*4^l)*wrongWeight w M i ^ l := by
  let k := weightMedian w M hM
  let p0 := p (probe k)
  let p1 := p (probe (k+1))
  let a := comparatorTruth i k
  let b := comparatorTruth i (k+1)
  let W := wrongWeight w M i
  let G := (3/4:ℝ)^l*W^l
  let B := (4:ℝ)^l*W^l
  have hmed := (weightMedian_properties w M hM).1
  change k < M at hmed
  have hq0 := hquery k hmed.le
  have hq1 := hquery (k+1) (by omega)
  have hg : 1-2*r  ≤  bitMass p0 a*bitMass p1 b := by
    have hm := mul_le_mul hq0 hq1 (by linarith [hr.2]) (by
      exact le_trans (by linarith [hr.2] : 0≤1-r) hq0)
    change (1-r)*(1-r)  ≤  bitMass p0 a*bitMass p1 b at hm
    nlinarith [sq_nonneg r]
  have hW := wrongWeight_nonneg w M i
  have hGB : G ≤ B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num : (3/4:ℝ) ≤ 4) _) (pow_nonneg hW _)
  have hpoint (u v : Bool) :
      wrongWeight (updateMedianWeights w k u v) M i ^ l  ≤  if u=a ∧ v=b then G else B := by
    by_cases h : u=a ∧ v=b
    · rw [if_pos h,h.1,h.2]
      have hh := wrongWeight_good w M i hi hM
      change wrongWeight (updateMedianWeights w k a b) M i  ≤  (3/4)*W at hh
      exact (pow_le_pow_left₀ (wrongWeight_nonneg _ _ _) hh l).trans_eq (mul_pow _ _ _)
    · rw [if_neg h]
      have hh := wrongWeight_bad w M i k u v
      exact (pow_le_pow_left₀ (wrongWeight_nonneg _ _ _) hh l).trans_eq (mul_pow _ _ _)
  let L := fun u v : Bool => if u=a ∧ v=b then G else B
  have hb0 := (hp (probe k)).1
  have hb1 := (hp (probe k)).2
  have hc0 := (hp (probe (k+1))).1
  have hc1 := (hp (probe (k+1))).2
  change fullRisk p _ 2 (medianBlock probe M hM w)  ≤  _
  have h1 : fullRisk p (fun y => wrongWeight y M i ^ l) 2 (medianBlock probe M hM w)
       ≤  (1-p0)*((1-p1)*L false false+p1*L false true)+
        p0*((1-p1)*L true false+p1*L true true) := by
    change (1-p0)*((1-p1)*wrongWeight (updateMedianWeights w k false false) M i ^ l+
      p1*wrongWeight (updateMedianWeights w k false true) M i ^ l)+
      p0*((1-p1)*wrongWeight (updateMedianWeights w k true false) M i ^ l+
      p1*wrongWeight (updateMedianWeights w k true true) M i ^ l)  ≤  _
    exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hpoint false false) (sub_nonneg.mpr hc1))
        (mul_le_mul_of_nonneg_left (hpoint false true) hc0)) (sub_nonneg.mpr hb1))
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hpoint true false) (sub_nonneg.mpr hc1))
        (mul_le_mul_of_nonneg_left (hpoint true true) hc0)) hb0)
  let P := bitMass p0 a*bitMass p1 b
  have he : (1-p0)*((1-p1)*L false false+p1*L false true)+
        p0*((1-p1)*L true false+p1*L true true)=P*G+(1-P)*B := by
    dsimp [P,L]
    cases a <;> cases b <;> simp [bitMass] <;> ring
  rw [he] at h1
  have hP : 1-2*r ≤ P := hg
  have hh := mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hGB)
  have h2 : P*G+(1-P)*B ≤ (1-2*r)*G+2*r*B := by nlinarith
  calc
    _  ≤  _ := h1.trans h2
    _ = _ := by dsimp [G,B,W]; ring

/-- Moment contraction through actual chosen successive median blocks. -/
theorem iterateMoment {Q X : Type} (p : Q → ℝ) (hp : ∀ q,0 ≤ p q ∧ p q ≤ 1)
    (m : ℕ) (step : X → FullTree Q X m) (V : X → ℝ) (β : ℝ)
    (hβ : 0 ≤ β) (hstep : ∀ x, fullRisk p V m (step x) ≤ β*V x) :
    ∀ T x, fullRisk p V (m*T) (iterateBlock m step T x) ≤ β^T*V x := by
  intro T
  induction T with
  | zero => intro x; simp [iterateBlock,fullRisk]
  | succ T ih =>
    intro x
    change fullRisk p _ (m*T+m) _  ≤  _
    rw [iterateBlock,graftRisk]
    have h := fullRisk_mono' p hp
      (fun x => fullRisk p V (m*T) (iterateBlock m step T x))
      (fun x => β^T*V x) ih m (step x)
    rw [fullRisk_mul'] at h
    have h' := mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hβ T)
    rw [pow_succ]
    nlinarith [h,h']

def maxWeightIndex (w : SearchWeights) (M : ℕ) (hM : 0 < M) : ℕ :=
  Classical.choose (Finset.exists_max_image (range M) w.val ⟨0,Finset.mem_range.mpr hM⟩)

theorem maxWeightIndex_prop (w : SearchWeights) (M : ℕ) (hM : 0 < M) :
    maxWeightIndex w M hM < M ∧ ∀ j < M,w.val j ≤ w.val (maxWeightIndex w M hM) := by
  have h := Classical.choose_spec (Finset.exists_max_image (range M) w.val ⟨0,Finset.mem_range.mpr hM⟩)
  exact ⟨Finset.mem_range.mp h.1,fun j hj => h.2 j (Finset.mem_range.mpr hj)⟩

theorem maxWeight_wrong_indicator (w : SearchWeights) (M i l : ℕ) (hi : i < M) (hM : 0 < M) :
    (if maxWeightIndex w M hM=i then (0:ℝ) else 1) ≤ wrongWeight w M i^l := by
  by_cases h : maxWeightIndex w M hM=i
  · simp [h,pow_nonneg (wrongWeight_nonneg w M i) l]
  · rw [if_neg h]
    have hk := maxWeightIndex_prop w M hM
    have hj : maxWeightIndex w M hM ∈ (range M).erase i :=
      Finset.mem_erase.mpr ⟨h,Finset.mem_range.mpr hk.1⟩
    have hs := Finset.single_le_sum (f := w.val) (fun j _ => (w.property j).le) hj
    have hW : 1 ≤ wrongWeight w M i := by
      unfold wrongWeight
      apply (le_div_iff₀ (w.property i)).2
      rw [one_mul]
      exact (hk.2 i hi).trans hs
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hW l

def medianSearchTree {Q : Type} (probe : ℕ → Q) (M : ℕ) (hM : 0<M) (T : ℕ) :
    FullTree Q ℕ (2*T) :=
    mapFullTree (fun w => maxWeightIndex w M hM) (2*T)
      (iterateBlock 2 (medianBlock probe M hM) T ⟨fun _ => 1,fun _ => by norm_num⟩)

/-- Observable finite ordered search with a power-moment reliability
guarantee. Every step chooses two adjacent median cuts from previous
responses. The target index is used only in this proof. -/
theorem medianSearch_risk {Q : Type} (p : Q → ℝ) (hp : ∀ q,0 ≤ p q ∧ p q ≤ 1)
    (probe : ℕ → Q) (M : ℕ) (hM : 0 < M) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1/2)
    (l T : ℕ) :
    (∀ b, adaptiveReport (2*T) (medianSearchTree probe M hM T) b < M) ∧
      (∀ i < M, (∀ j ≤ M,1-r ≤ bitMass (p (probe j)) (comparatorTruth i j)) →
        fullRisk p (fun y => if y=i then (0:ℝ) else 1) (2*T) (medianSearchTree probe M hM T) ≤
        ((1-2*r)*(3/4:ℝ)^l+2*r*4^l)^T*((M:ℝ)-1)^l) := by
  let w0 : SearchWeights := ⟨fun _ => 1,fun _ => by norm_num⟩
  let step := medianBlock probe M hM
  let tree := iterateBlock 2 step T w0
  change (∀ b, adaptiveReport (2*T) (mapFullTree (fun w => maxWeightIndex w M hM) (2*T) tree) b < M) ∧
    (∀ i < M, (∀ j ≤ M,1-r≤bitMass (p (probe j)) (comparatorTruth i j)) →
      fullRisk p (fun y => if y=i then (0:ℝ) else 1) (2*T) (mapFullTree (fun w => maxWeightIndex w M hM) (2*T) tree)
        ≤ ((1-2*r)*(3/4:ℝ)^l+2*r*4^l)^T*((M:ℝ)-1)^l)
  refine ⟨?_,?_⟩
  · intro b
    -- Mapping terminal reports preserves the selected valid index.
    have he : ∀ n (t : FullTree Q SearchWeights n) b,
        adaptiveReport n (mapFullTree (fun w => maxWeightIndex w M hM) n t) b=
          maxWeightIndex (adaptiveReport n t b) M hM := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro t b
        simp only [adaptiveReport,mapFullTree]
        split <;> simp_all
    rw [he]
    exact (maxWeightIndex_prop _ M hM).1
  · intro i hi hquery
    let β := (1-2*r)*(3/4:ℝ)^l+2*r*4^l
    have hβ : 0 ≤ β := add_nonneg (mul_nonneg (by linarith [hr.2]) (by positivity)) (mul_nonneg (mul_nonneg (by norm_num) hr.1) (by positivity))
    have hm := iterateMoment p hp 2 step (fun w => wrongWeight w M i^l) β hβ
      (fun w => medianBlock_moment p hp probe M i hi hM r hr hquery l w) T w0
    have hW : wrongWeight w0 M i=(M:ℝ)-1 := by
      rw [wrongWeight_eq_total w0 M i hi]
      simp [w0,cumulativeWeight]
    rw [hW] at hm
    rw [mapFullRisk]
    have hh := fullRisk_mono' p hp _ _ (fun w => maxWeight_wrong_indicator w M i l hi hM) (2*T) tree
    exact hh.trans hm

#print axioms medianBlock_moment
#print axioms iterateMoment
#print axioms medianSearch_risk
end
end O35Formal

