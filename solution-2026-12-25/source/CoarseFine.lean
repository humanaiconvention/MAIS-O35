import CoarseNative
import FineScore
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def clipScore (y : ℝ) : ℝ := max (-1) (min 1 y)

theorem clipScore_bounds (y : ℝ) : -1 ≤ clipScore y ∧ clipScore y ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clipScore_loss (s y : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) :
    |s-clipScore y| ≤ |s-y| := by
  unfold clipScore
  by_cases hy : y ≤ 1
  · rw [min_eq_right hy]
    by_cases hz : -1 ≤ y
    · rw [max_eq_right hz]
    · rw [max_eq_left (le_of_not_ge hz),abs_of_nonneg (by linarith [hs.1]),abs_of_nonneg (by linarith [hs.1])]
      linarith
  · rw [min_eq_left (le_of_not_ge hy),max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
      abs_of_nonpos (by linarith [hs.2]),abs_of_nonpos (by linarith [hs.2])]
    linarith

theorem clipScore_loss_bound (s y : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) : |s-clipScore y| ≤ 2 := by
  have hy := clipScore_bounds y
  apply abs_le.mpr
  constructor <;> linarith [hs.1,hs.2,hy.1,hy.2]

/-- Compose actual coarse routing with fine rank recovery. Every fine tree
is selected by the observed coarse report, never the unknown true index.
The assumed good cell geometry is used only in the risk proof. -/
theorem native_coarse_fine_score_policy (lam δ ζ : ℝ) (u : Utility) (hu : utilityAdmissible lam u)
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (K : Set Model) (q : Query) (M : ℕ) (hM : 0 < M)
    (cut : ℕ → ℝ) (hcut : ∀ j,0 < j → j < M → -1 ≤ cut j ∧ cut j ≤ 1)
    (g r : ℝ) (hg : 0 < g ∧ g ≤ 2) (hr : 0 < r ∧ r ≤ 1/2)
    (hrbound : ζ+(1-2*ζ)*(δ/((lam/(1+lam))*g/2)) ≤ r)
    (m l T : ℕ) (hl : 5 ≤ l) (hcap : 2*(2*Real.sqrt (r*(1-r)))^m ≤ (3/16:ℝ)^l)
    (h : ℝ) (hh : 0 < h) (n a : ℕ) (hi : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hhi : ∀ j,hi j ≤ 2^n) (hc : ∀ j,Monotone (c j))
    (hcube : ∀ j k, k < hi j → -1 ≤ c j k ∧ c j k ≤ 1)
    (hspace : ∀ j i k, i < hi j-1 → k < hi j-1 → i≠k →
      h ≤ |(c j i+c j (i+1))/2-(c j k+c j (k+1))/2|) :
    ∃ tree : FullTree NativeLabel ℝ ((5*n)+m*(2*T)),∀ w : World lam δ ζ u K,
      (∃ i < M,
        (∀ j,0 < j → j < M →
          (j ≤ i → g ≤ queryScore (gap u) w.truth q-cut j) ∧
          (i < j → g ≤ cut j-queryScore (gap u) w.truth q)) ∧
        (∃ k < hi i,|queryScore (gap u) w.truth q-c i k| ≤ h) ∧
        (∀ k < hi i,|queryScore (gap u) w.truth q-c i k| ≤ h*(a:ℝ))) →
      fullRisk (nativeLabelMean w) (fun y => |queryScore (gap u) w.truth q-y|) ((5*n)+m*(2*T)) tree
         ≤  5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/(lam/(1+lam)))^3/h^2+
        2*((7/8:ℝ)^T*((M:ℝ)-1))^l := by
  classical
  obtain ⟨coarse,hcoarse⟩ := native_coarse_cell_policy lam δ ζ u hu hlam hδ hz K q M hM cut hcut g r hg hr hrbound m l T hl hcap
  have hF := fun j => native_fine_score_policy lam δ ζ u hu hlam hδ hz K q h hh n (hi j) a (hhi j)
    (c j) (hc j) (hcube j) (fun i hi' k hk hne => hspace j i k hi' hk hne)
  choose fine hfine using hF
  let fine' := fun j => mapFullTree clipScore (5*n) (fine j)
  refine ⟨graftTree (5*n) fine' (m*(2*T)) coarse,?_⟩
  intro w hgood
  obtain ⟨i,hi',hgood,hcover,hrange⟩ := hgood
  let s := queryScore (gap u) w.truth q
  let p := nativeLabelMean w
  have hp := nativeLabelMean_bounds w hz
  have hs : -1 ≤ s ∧ s ≤ 1 := abs_le.mp (queryScore_bound (gap u) w.truth q
    (admissible_truth lam w.truth hlam.le w.margin) (utility_gap_bounds lam u hu))
  let R := 5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/(lam/(1+lam)))^3/h^2
  have hR : 0 ≤ R := by
    dsimp [R]
    have hz' := hz.1
    positivity
  have hFgood : fullRisk p (fun y => |s-y|) (5*n) (fine' i) ≤ R := by
    change fullRisk p _ (5*n) (mapFullTree clipScore (5*n) (fine i)) ≤ _
    rw [mapFullRisk]
    exact (fullRisk_mono' p hp _ _ (fun y => clipScore_loss s y hs) (5*n) (fine i)).trans
      (hfine i w hcover hrange)
  have hFbound (j : ℕ) : fullRisk p (fun y => |s-y|) (5*n) (fine' j) ≤ 2 := by
    change fullRisk p _ (5*n) (mapFullTree clipScore (5*n) (fine j)) ≤ _
    rw [mapFullRisk]
    have h := fullRisk_mono' p hp _ (fun _ => (2:ℝ)) (fun y => clipScore_loss_bound s y hs) (5*n) (fine j)
    simpa only [fullRisk_const'] using h
  have hpoint (j : ℕ) : fullRisk p (fun y => |s-y|) (5*n) (fine' j) ≤ 
      R+2*(if j=i then (0:ℝ) else 1) := by
    by_cases he : j=i
    · rw [he,if_pos rfl,mul_zero,add_zero]; exact hFgood
    · rw [if_neg he]; linarith [hFbound j]
  change fullRisk p (fun y => |s-y|) ((5*n)+m*(2*T)) _ ≤ _
  rw [graftRisk]
  have hf := fullRisk_mono' p hp _ _ hpoint (m*(2*T)) coarse
  rw [fullRisk_add',fullRisk_const',fullRisk_mul'] at hf
  have hh' := hcoarse w i hi' hgood
  change fullRisk p (fun y => if y=i then (0:ℝ) else 1) (m*(2*T)) coarse ≤ _ at hh'
  change _ ≤ R+2*((7/8:ℝ)^T*((M:ℝ)-1))^l
  linarith [hf,hh']

#print axioms native_coarse_fine_score_policy
end
end O35Formal

