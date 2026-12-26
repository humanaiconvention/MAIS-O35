import Envelope

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace O35Formal
noncomputable section

def bareReport : NativeReportSpace := (false, fun _ => ⟨0,by norm_num⟩)

def pureValue {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ)
    (k : ℕ) (z : Option ↥S → ℝ) (t : NativePurePolicy k) : ℝ :=
  ∑ i, z i * nativeConstraint (S:=S) c t i

def envelopeValue {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ)
    (k : ℕ) (z : Option ↥S → ℝ) : ℝ := sInf (Set.range (pureValue S c k z))

theorem pureValue_nonneg {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (k : ℕ) (z : Option ↥S → ℝ) (hzn : priorNonneg z) (t : NativePurePolicy k) :
    0 ≤ pureValue S c k z t := by
  unfold pureValue
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (hzn i)
  cases i with
  | none => exact fairCost_nonneg c hc k t
  | some w => exact (nativeFullRisk_bounds w.val hlam hz k t).1

theorem envelopeValue_le {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (k : ℕ) (z : Option ↥S → ℝ) (hzn : priorNonneg z) (t : NativePurePolicy k) :
    envelopeValue S c k z ≤ pureValue S c k z t := by
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨t,rfl⟩; exact pureValue_nonneg hlam hz S c hc k z hzn t⟩
  · exact ⟨t,rfl⟩

theorem envelopeValue_near {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ)
    (k : ℕ) (z : Option ↥S → ℝ) (e : ℝ) (he : 0 < e) :
    ∃ t : NativePurePolicy k, pureValue S c k z t ≤ envelopeValue S c k z+e := by
  obtain ⟨r,⟨t,rfl⟩,hr⟩ := exists_lt_of_csInf_lt
    (show (Set.range (pureValue S c k z)).Nonempty from ⟨_,idleTree none bareReport k,rfl⟩)
    (show envelopeValue S c k z < envelopeValue S c k z+e by linarith)
  exact ⟨t,hr.le⟩

theorem pureValue_zero {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ)
    (z : Option ↥S → ℝ) (y : NativeReportSpace) :
    pureValue S c 0 z y = ∑ i, z i * auxLoss S i y := by
  unfold pureValue
  apply Finset.sum_congr rfl
  intro i hi
  cases i <;> rfl

theorem pureValue_step {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ)
    (k : ℕ) (z : Option ↥S → ℝ) (t : NativePurePolicy (k+1)) :
    pureValue S c (k+1) z t = priceAt (auxPrice c) z t.1 +
      pureValue S c k (splitPrior (auxMean S) z t.1 false) t.2.1 +
      pureValue S c k (splitPrior (auxMean S) z t.1 true) t.2.2 := by
  unfold pureValue priceAt
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases i <;> simp [nativeConstraint,auxPrice,splitPrior,auxMean,bitMass,nativeFullRisk,fullRisk,fairCost] <;> ring

theorem envelopeValue_base {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ)
    (z : Option ↥S → ℝ) (e : ℝ) (he : 0 < e) :
    ∃ y : NativeReportSpace,
      (∑ i, z i * auxLoss S i y) ≤ envelopeValue S c 0 z+e := by
  obtain ⟨y,hy⟩ := envelopeValue_near S c 0 z e he
  have heq := pureValue_zero S c z (show NativeReportSpace from y)
  rw [heq] at hy
  exact ⟨y,hy⟩

theorem envelopeValue_step {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (k : ℕ) (z : Option ↥S → ℝ) (hzn : priorNonneg z) (e : ℝ) (he : 0 < e) :
    ∃ q : NativeLabel, priceAt (auxPrice c) z q +
      envelopeValue S c k (splitPrior (auxMean S) z q false) +
      envelopeValue S c k (splitPrior (auxMean S) z q true) ≤ envelopeValue S c (k+1) z+e := by
  obtain ⟨t,ht⟩ := envelopeValue_near S c (k+1) z e he
  rw [pureValue_step] at ht
  refine ⟨t.1,?_⟩
  have hl := envelopeValue_le hlam hz S c hc k (splitPrior (auxMean S) z t.1 false)
    (splitPrior_nonneg (auxMean S) (auxMean_bounds hz S) z hzn t.1 false) t.2.1
  have hr := envelopeValue_le hlam hz S c hc k (splitPrior (auxMean S) z t.1 true)
    (splitPrior_nonneg (auxMean S) (auxMean_bounds hz S) z hzn t.1 true) t.2.2
  linarith

theorem fullFairCost_eq {Q Y : Type} (c : Q → ℝ) :
    ∀ k (t : FullTree Q Y k), fairCost c k t =
      pricedRisk (fun _ => 1/2) (fun _ => 0) c (fullToTree k t) := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    simp only [fullToTree, fairCost, pricedRisk, ih]
    ring

theorem pureValue_pad {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hi : c none=0)
    (k j : ℕ) (hj : k ≤ j) (z : Option ↥S → ℝ) (t : NativePurePolicy k) :
    pureValue S c j z (padTree none j (fullToTree k t)) = pureValue S c k z t := by
  have hd : depth (fullToTree k t) ≤ j := by rw [fullToTree_depth]; exact hj
  unfold pureValue
  apply Finset.sum_congr rfl
  intro i hi'
  congr 1
  cases i with
  | none =>
    simp only [nativeConstraint]
    rw [padFairCost c none hi j _ hd]
    exact (fullFairCost_eq c k t).symm
  | some w =>
    simp only [nativeConstraint,nativeFullRisk]
    rw [padRisk _ _ none j _ hd, fullRisk_eq_tree]

theorem envelopeValue_antitone_step {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q) (hi : c none=0)
    (k : ℕ) (z : Option ↥S → ℝ) (hzn : priorNonneg z) :
    envelopeValue S c (k+1) z ≤ envelopeValue S c k z := by
  apply le_csInf
  · exact ⟨_,idleTree none bareReport k,rfl⟩
  · rintro _ ⟨t,rfl⟩
    have h := envelopeValue_le hlam hz S c hc (k+1) z hzn (padTree none (k+1) (fullToTree k t))
    rwa [pureValue_pad S c hi k (k+1) (by omega)] at h

#print axioms pureValue_nonneg
#print axioms envelopeValue_le
#print axioms envelopeValue_near
#print axioms pureValue_step
#print axioms envelopeValue_base
#print axioms envelopeValue_step
#print axioms fullFairCost_eq
#print axioms pureValue_pad
#print axioms envelopeValue_antitone_step
end
end O35Formal

