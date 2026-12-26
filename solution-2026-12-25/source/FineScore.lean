import SeparatedCharge
import RankLimited
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Full uniform fine-stage construction for ANY public occupied coordinate
centers with separated midpoint cuts. The tree depth is logarithmic in
the number of occupied centers rather than the size of a full coordinate grid.
The result only requires the truth to lie in the stated coarse window; no
hidden-state information is passed into the observer. -/
theorem native_fine_score_policy (lam δ ζ : ℝ) (u : Utility)
    (hu : utilityAdmissible lam u) (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hz : 0 ≤ ζ ∧ ζ < 1/2) (K : Set Model) (q : Query)
    (h : ℝ) (hh : 0 < h) (n hi m : ℕ) (hhi : hi ≤ 2^n)
    (c : ℕ → ℝ) (hc : Monotone c)
    (hcube : ∀ j < hi, -1 ≤ c j ∧ c j ≤ 1)
    (hspace : ∀ i < hi-1, ∀ j < hi-1, i ≠ j →
      h ≤ |(c i+c (i+1))/2-(c j+c (j+1))/2|) :
    ∃ t : FullTree NativeLabel ℝ (5*n),∀ w : World lam δ ζ u K,
      (∃ i < hi, |queryScore (gap u) w.truth q-c i| ≤ h) →
      (∀ i < hi, |queryScore (gap u) w.truth q-c i| ≤ h*(m:ℝ)) →
      fullRisk (nativeLabelMean w) (fun y => |queryScore (gap u) w.truth q-y|) (5*n) t
      ≤ 5*h+160*ζ^3*h*(m:ℝ)^2+320*(2*δ/(lam/(1+lam)))^3/h^2 := by
  classical
  obtain ⟨probe,hprobe⟩ := native_weighted_majority_cut lam δ ζ u hu hlam hδ hz K q (h/2) (by positivity)
  let t := rankTreeLimited none probe c n 0 hi
  refine ⟨majorityCompile n t,?_⟩
  intro w hcover hrange
  let s := queryScore (gap u) w.truth q
  let p := fun q => majorityFive (nativeLabelMean w q)
  have hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1 := fun q =>
    ⟨(majorityFive_errorBound _ (nativeLabelMean_bounds w hz q)).1,
      (majorityFive_errorBound _ (nativeLabelMean_bounds w hz q)).2.1⟩
  obtain ⟨i,hii,hci⟩ := hcover
  have hcr := rankTreeLimited_weighted_charge p hp none probe c hc s n 0 hi i (Nat.zero_le _) hii (by simpa using hhi)
  rw [majorityCompile_risk]
  change fullRisk p _ n t ≤ _
  let mid := fun j => (c j+c (j+1))/2
  let charge := fun j => 2*(1-p (probe (mid j)))*max 0 (s-mid j)+2*p (probe (mid j))*max 0 (mid j-s)
  have hbound : ∀ j < hi-1, -1 ≤ mid j ∧ mid j ≤ 1 := by
    intro j hj
    have h1 := hcube j (by omega)
    have h2 := hcube (j+1) (by omega)
    dsimp [mid]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  have hpoint (j : ℕ) (hj : j < hi-1) : charge j ≤ 2*|mid j-s| ∧
      (h ≤ |mid j-s| → charge j ≤ 80*(ζ^3*|mid j-s|+(2*δ/(lam/(1+lam)))^3/|mid j-s|^2)) := by
    have hh' := hprobe w (mid j) (hbound j hj)
    dsimp only at hh'
    change charge j ≤ 2*|s-mid j| ∧ (2*(h/2) ≤ |s-mid j| →
      charge j ≤ 80*(ζ^3*|s-mid j|+(2*δ/(lam/(1+lam)))^3/|s-mid j|^2)) at hh'
    rw [show 2*(h/2)=h by ring,abs_sub_comm] at hh'
    exact hh'
  have hR (j : ℕ) (hj : j < hi-1) : |mid j-s| ≤ h*(m:ℝ) := by
    have h1 := abs_le.mp (hrange j (by omega))
    have h2 := abs_le.mp (hrange (j+1) (by omega))
    change - (h*(m:ℝ)) ≤ s-c j ∧ s-c j ≤ h*(m:ℝ) at h1
    change - (h*(m:ℝ)) ≤ s-c (j+1) ∧ s-c (j+1) ≤ h*(m:ℝ) at h2
    apply abs_le.mpr
    dsimp [mid]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  have hsum := separated_charge_sum (Finset.Ico 0 (hi-1)) mid charge s h ζ (2*δ/(lam/(1+lam))) m
    hh hz.1 (by positivity)
    (fun i hi' j hj hne => hspace i (Finset.mem_Ico.mp hi').2 j (Finset.mem_Ico.mp hj).2 hne)
    (fun i hi' => hR i (Finset.mem_Ico.mp hi').2)
    (fun i hi' => (hpoint i (Finset.mem_Ico.mp hi').2).1)
    (fun i hi' => (hpoint i (Finset.mem_Ico.mp hi').2).2)
  change localRankCharge p probe c s 0 hi ≤ _ at hsum
  change |s-c i| ≤ h at hci
  change fullRisk p (fun y => |s-y|) n t ≤ _ at hcr
  linarith

#print axioms native_fine_score_policy
end
end O35Formal

