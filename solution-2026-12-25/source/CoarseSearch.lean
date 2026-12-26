import MedianSearch
import VoteCompile
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem medianMoment_rate (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1/2) (l : ℕ) (hl : 5 ≤ l)
    (hc : 2*r ≤ (3/16:ℝ)^l) :
    (1-2*r)*(3/4:ℝ)^l+2*r*4^l ≤ (7/8:ℝ)^l := by
  have hA := mul_le_mul_of_nonneg_right hc (show 0 ≤ (4:ℝ)^l by positivity)
  rw [←mul_pow] at hA
  norm_num at hA
  have hB : (1-2*r)*(3/4:ℝ)^l ≤ (3/4:ℝ)^l := by
    simpa using mul_le_mul_of_nonneg_right (show 1-2*r ≤ 1 by linarith [hr.1]) (show 0 ≤ (3/4:ℝ)^l by positivity)
  have h5 : (2:ℝ) ≤ (7/6:ℝ)^l := by
    calc
      _  ≤  (7/6:ℝ)^5 := by norm_num
      _  ≤  _ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7/6) hl
  have h := mul_le_mul_of_nonneg_right h5 (show 0 ≤ (3/4:ℝ)^l by positivity)
  rw [←mul_pow] at h
  norm_num at h
  linarith

/-- Full observable ordered search with actual repeated native queries and
unrestricted table dependence of underlying response means. The only
hypothesis about this world is that all its public threshold comparisons
are correct with probability ≥1-r. No known-table knowledge is used in the
query selection. -/
theorem native_ordered_coarse_policy
    (lam δ ζ : ℝ) (u : Utility) (K : Set Model) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (probe : ℕ → NativeLabel) (M : ℕ) (hM : 0 < M) (r : ℝ) (hr : 0 < r ∧ r ≤ 1/2)
    (m l T : ℕ) (hl : 5 ≤ l)
    (hcap : 2*(2*Real.sqrt (r*(1-r)))^m ≤ (3/16:ℝ)^l) :
    ∃ tree : FullTree NativeLabel ℕ (m*(2*T)),∀ w : World lam δ ζ u K,∀ i < M,
      (∀ j ≤ M,1-r ≤ bitMass (nativeLabelMean w (probe j)) (comparatorTruth i j)) →
      fullRisk (nativeLabelMean w) (fun y => if y=i then (0:ℝ) else 1) (m*(2*T)) tree
         ≤  ((7/8:ℝ)^T*((M:ℝ)-1))^l := by
  refine ⟨voteCompile m (2*T) (medianSearchTree probe M hM T),?_⟩
  intro w i hi hquery
  let p := nativeLabelMean w
  let pp := fun q => voteProb (p q) m
  let r' := (2*Real.sqrt (r*(1-r)))^m
  have hr' : 0 ≤ r' ∧ r' ≤ 1/2 := by
    constructor
    · dsimp [r']; positivity
    · have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/16) (by norm_num : (3/16:ℝ) ≤ 1) (n := l)
      change 2*r' ≤ _ at hcap
      linarith
  have hpp : ∀ q,0 ≤ pp q ∧ pp q ≤ 1 := fun q => voteProb_bounds _ (nativeLabelMean_bounds w hz q) m
  have hquery' : ∀ j ≤ M,1-r' ≤ bitMass (pp (probe j)) (comparatorTruth i j) := by
    intro j hj
    have hh := hquery j hj
    have hv := voteProb_affinity (p (probe j)) r (nativeLabelMean_bounds w hz _) hr m
    cases hb : comparatorTruth i j with
    | false =>
      rw [hb] at hh
      change 1-r ≤ 1-p (probe j) at hh
      have h := hv.1 (by linarith)
      change 1-r' ≤ 1-pp (probe j)
      exact sub_le_sub_left h _
    | true =>
      rw [hb] at hh
      change 1-r ≤ p (probe j) at hh
      have h := hv.2 (by linarith)
      change 1-r' ≤ pp (probe j)
      dsimp [pp,r'] at *
      linarith
  have h := (medianSearch_risk pp hpp probe M hM r' hr' l T).2 i hi hquery'
  rw [voteCompile_risk]
  refine h.trans ?_
  have hb := medianMoment_rate r' hr' l hl hcap
  have hbn : 0 ≤ (1-2*r')*(3/4:ℝ)^l+2*r'*4^l :=
    add_nonneg (mul_nonneg (by linarith [hr'.2]) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num) hr'.1) (by positivity))
  have hmp : 0 ≤ (M:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hM)))
  calc
    _  ≤  ((7/8:ℝ)^l)^T*((M:ℝ)-1)^l :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbn hb T) (pow_nonneg hmp _)
    _ = _ := by rw [←pow_mul,Nat.mul_comm l T,pow_mul,←mul_pow]

#print axioms medianMoment_rate
#print axioms native_ordered_coarse_policy
end
end O35Formal

