import CoarseFine
import MedianThree
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Shifted grids need no random good-grid selector: pairwise separated
internal thresholds ensure that at most one grid can have a near tie.
This lemma does not assume regularly spaced or fully occupied cells. -/
theorem two_safe_grids (M : Fin 3 → ℕ) (cut : Fin 3 → ℕ → ℝ) (s g : ℝ)
    (hcross : ∀ a b : Fin 3,a≠b → ∀ j k,0 < j → j < M a → 0 < k → k < M b →
      2*g ≤ |cut a j-cut b k|) :
    ∃ a b : Fin 3,a≠b ∧
      (∀ j,0 < j → j < M a → g ≤ |s-cut a j|) ∧ (∀ k,0 < k → k < M b → g ≤ |s-cut b k|) := by
  classical
  let safe := fun a : Fin 3 => ∀ j,0 < j → j < M a → g ≤ |s-cut a j|
  have bad (a b : Fin 3) (hne : a≠b) (ha : ¬safe a) (hb : ¬safe b) : False := by
    dsimp [safe] at ha hb
    push_neg at ha hb
    obtain ⟨j,hj1,hj2,hj3⟩ := ha
    obtain ⟨k,hk1,hk2,hk3⟩ := hb
    have h := hcross a b hne j k hj1 hj2 hk1 hk2
    have ht := abs_sub_le (cut a j) s (cut b k)
    rw [abs_sub_comm (cut a j) s] at ht
    linarith
  by_cases h0 : safe 0
  · by_cases h1 : safe 1
    · exact ⟨0,1,by decide,h0,h1⟩
    · have h2 : safe 2 := by by_contra hh; exact bad 1 2 (by decide) h1 hh
      exact ⟨0,2,by decide,h0,h2⟩
  · have h1 : safe 1 := by by_contra hh; exact bad 0 1 (by decide) h0 hh
    have h2 : safe 2 := by by_contra hh; exact bad 0 2 (by decide) h0 hh
    exact ⟨1,2,by decide,h1,h2⟩

/-- Three public shifted coarse covers, each with its own local occupied
fine centers. The resulting actual score tree is uniform over every
persistent legal table and does not require a hypothesis that a particular
grid is good. The only geometric inputs are the public cover and
cross-grid separation. -/
theorem native_three_grid_score_policy (lam δ ζ : ℝ) (u : Utility) (hu : utilityAdmissible lam u)
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2) (K : Set Model) (q : Query)
    (M : Fin 3 → ℕ) (hM : ∀ a,0 < M a)
    (cut : Fin 3 → ℕ → ℝ) (hcut : ∀ a j,0 < j → j < M a → -1 ≤ cut a j ∧ cut a j ≤ 1)
    (g r : ℝ) (hg : 0 < g ∧ g ≤ 2) (hr : 0 < r ∧ r ≤ 1/2)
    (hrbound : ζ+(1-2*ζ)*(δ/((lam/(1+lam))*g/2)) ≤ r)
    (m l T : ℕ) (hl : 5 ≤ l) (hcap : 2*(2*Real.sqrt (r*(1-r)))^m ≤ (3/16:ℝ)^l)
    (h : ℝ) (hh : 0 < h) (n a : ℕ) (hi : Fin 3 → ℕ → ℕ) (c : Fin 3 → ℕ → ℕ → ℝ)
    (hhi : ∀ k j,hi k j ≤ 2^n) (hc : ∀ k j,Monotone (c k j))
    (hcube : ∀ k j i, i < hi k j → -1 ≤ c k j i ∧ c k j i ≤ 1)
    (hspace : ∀ k j i i', i < hi k j-1 → i' < hi k j-1 → i≠i' →
      h ≤ |(c k j i+c k j (i+1))/2-(c k j i'+c k j (i'+1))/2|)
    (hcross : ∀ k k' : Fin 3,k≠k' → ∀ j j',0 < j → j < M k → 0 < j' → j' < M k' →
      2*g ≤ |cut k j-cut k' j'|)
    (hcover : ∀ w : World lam δ ζ u K,∀ k : Fin 3, ∃ i < M k,
      (∀ j,0 < j → j < M k →
        (j ≤ i → cut k j ≤ queryScore (gap u) w.truth q) ∧
        (i < j → queryScore (gap u) w.truth q ≤ cut k j)) ∧
      (∃ j < hi k i,|queryScore (gap u) w.truth q-c k i j| ≤ h) ∧
      (∀ j < hi k i,|queryScore (gap u) w.truth q-c k i j| ≤ h*(a:ℝ)))
    (B : ℝ) (hB : ∀ k,((7/8:ℝ)^T*((M k:ℝ)-1))^l ≤ B) :
    ∃ tree : FullTree NativeLabel ℝ (((5*n)+m*(2*T))*3),∀ w : World lam δ ζ u K,
      fullRisk (nativeLabelMean w) (fun y => |queryScore (gap u) w.truth q-y|) (((5*n)+m*(2*T))*3) tree
         ≤  2*(5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/(lam/(1+lam)))^3/h^2+2*B) := by
  classical
  have htrees := fun k => native_coarse_fine_score_policy lam δ ζ u hu hlam hδ hz K q (M k) (hM k)
    (cut k) (hcut k) g r hg hr hrbound m l T hl hcap h hh n a (hi k) (c k) (hhi k) (hc k) (hcube k)
    (hspace k)
  choose tree htree using htrees
  let d := (5*n)+m*(2*T)
  refine ⟨mapFullTree medianVector (d*3) (batchFullTree d 3 tree),?_⟩
  intro w
  let s := queryScore (gap u) w.truth q
  obtain ⟨k,k',hne,hk,hk'⟩ := two_safe_grids M cut s g hcross
  let R := 5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/(lam/(1+lam)))^3/h^2+2*B
  have hgood (k : Fin 3) (hsafe : ∀ j,0 < j → j < M k → g ≤ |s-cut k j|) :
      fullRisk (nativeLabelMean w) (fun y => |s-y|) d (tree k) ≤ R := by
    obtain ⟨i,hi',hweak,hclose,hrange⟩ := hcover w k
    have hmargin : ∀ j,0 < j → j < M k →
      (j ≤ i → g ≤ s-cut k j) ∧ (i < j → g ≤ cut k j-s) := by
      intro j hj1 hj2
      obtain ⟨hL,hR⟩ := hweak j hj1 hj2
      have hs := hsafe j hj1 hj2
      constructor
      · intro hj
        have hns : 0 ≤ s-cut k j := sub_nonneg.mpr (hL hj)
        simpa [abs_of_nonneg hns] using hs
      · intro hj
        have hns : s-cut k j ≤ 0 := sub_nonpos.mpr (hR hj)
        rw [abs_of_nonpos hns] at hs
        linarith
    have hf := htree k w ⟨i,hi',hmargin,hclose,hrange⟩
    change fullRisk (nativeLabelMean w) (fun y => |s-y|) d (tree k) ≤ _ at hf
    dsimp [R]
    linarith [hB k]
  have hmed := medianBatch_risk (nativeLabelMean w) (nativeLabelMean_bounds w hz) d tree s k k' hne
  change _ ≤ 2*R
  exact hmed.trans (by linarith [hgood k hk,hgood k' hk'])

#print axioms two_safe_grids
#print axioms native_three_grid_score_policy
end
end O35Formal

