import ThreeGrid
import FullFromScore
import CoarseBudget
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Public occupied-cell data for one of the original sixteen scores.
No table values, posterior truth, or read observations belong to these
data. Interior coarse cuts of different shifted grids are separated,
while the local fine cover uses all occupied scores in its coarse cell. -/
structure PublicScoreCover (lam : ℝ) (u : Utility) (K : Set Model) (q : Query)
    (h g : ℝ) (n a Mmax : ℕ) where
  M : Fin 3 → ℕ
  Mpos : ∀ k,0 < M k
  Mbound : ∀ k,M k ≤ Mmax
  cut : Fin 3 → ℕ → ℝ
  cutBounds : ∀ k j,0 < j → j < M k → -1 ≤ cut k j ∧ cut k j ≤ 1
  hi : Fin 3 → ℕ → ℕ
  c : Fin 3 → ℕ → ℕ → ℝ
  countBound : ∀ k j,hi k j ≤ 2^n
  monotoneCenters : ∀ k j,Monotone (c k j)
  centerBounds : ∀ k j i, i < hi k j → -1 ≤ c k j i ∧ c k j i ≤ 1
  separatedCenters : ∀ k j i i', i < hi k j-1 → i' < hi k j-1 → i≠i' →
    h ≤ |(c k j i+c k j (i+1))/2-(c k j i'+c k j (i'+1))/2|
  separatedGrids : ∀ k k' : Fin 3,k≠k' → ∀ j j',0 < j → j < M k → 0 < j' → j' < M k' →
    2*g ≤ |cut k j-cut k' j'|
  coversTruth : ∀ model ∈ K, admissible lam model → ∀ k : Fin 3, ∃ i < M k,
    (∀ j,0 < j → j < M k →
      (j ≤ i → cut k j ≤ queryScore (gap u) model q) ∧
      (i < j → queryScore (gap u) model q ≤ cut k j)) ∧
    (∃ j < hi k i,|queryScore (gap u) model q-c k i j| ≤ h) ∧
    (∀ j < hi k i,|queryScore (gap u) model q-c k i j| ≤ h*(a:ℝ))

/-- Full native mixed-graph recovery from public separated occupied-cell
covers. The cap and physical expected MAX risk are controlled jointly, for
every persistent legal table. This theorem turns the remaining outer-rate
geometry into a finite public covering obligation. -/
theorem native_outer_from_public_covers (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (L δ0 τ h g r B : ℝ) (hlam : 0 < lam) (hu : utilityAdmissible lam u)
    (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2) (hL : 0 ≤ L) (hδ0 : 0 < δ0) (hτ : 0 < τ)
    (hO34 : O34Local lam u K L δ0) (hn : ∃ model ∈ K, admissible lam model)
    (hh : 0 < h) (hg : 0 < g ∧ g ≤ 2) (hr : 0 < r ∧ r < 1/2)
    (hrbound : ζ+(1-2*ζ)*(δ/((lam/(1+lam))*g/2)) ≤ r)
    (hB : 0 < B ∧ B ≤ 1) (n a Mmax : ℕ) (hMmax : 0 < Mmax)
    (e : Fin 16 ≃ (Fin 4 × Fin 4))
    (cover : ∀ j : Fin 16, PublicScoreCover lam u K (pureQuery (e j).1 (e j).2) h g n a Mmax) :
    ∃ N : ℕ, (N:ℝ) ≤ 48*(5*(n:ℝ)+2*(60/(-Real.log (2*Real.sqrt (r*(1-r))))+1)*
      (8*Real.log ((Mmax:ℝ)+1)+1)+320*(-Real.log B)/(-Real.log (2*Real.sqrt (r*(1-r))))) ∧
      ∃ t : NativePurePolicy N, ∀ w : World lam δ ζ u K, nativeFullRisk w N t ≤ 
        max (L/4) (1/(4*δ0))*(64*(5*h+160*ζ^3*h*(a:ℝ)^2+
          320*(2*δ/(lam/(1+lam)))^3/h^2+2*B)+τ) := by
  let A := 2*Real.sqrt (r*(1-r))
  have hAp : 0 < A := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hr.1 (by linarith [hr.2])))
  have hA2 : A^2 < 1 := by
    dsimp [A]
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hr.1.le (by linarith [hr.2]))]
    nlinarith [sq_pos_of_ne_zero (show r-1/2≠0 by linarith [hr.2])]
  have hA : A < 1 := by nlinarith
  obtain ⟨m,l,T,hl,hcap,hb,hcost⟩ := coarse_budget A B ⟨hAp,hA⟩ hB Mmax hMmax
  let d := ((5*n)+m*(2*T))*3
  let R := 2*(5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/(lam/(1+lam)))^3/h^2+2*B)
  have htrees : ∀ j : Fin 16,∃ t : FullTree NativeLabel ℝ d,∀ w : World lam δ ζ u K,
      fullRisk (nativeLabelMean w) (fun y => |score (gap u) w.truth (e j).1 (e j).2-y|) d t ≤ R := by
    intro j
    let G := cover j
    have hβ : ∀ k,((7/8:ℝ)^T*((G.M k:ℝ)-1))^l ≤ B := by
      intro k
      have hM : 0 ≤ (G.M k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (G.Mpos k)))
      apply (pow_le_pow_left₀ (mul_nonneg (by positivity) hM) (mul_le_mul_of_nonneg_left
        (show (G.M k:ℝ)-1 ≤ (Mmax:ℝ)-1 by exact sub_le_sub_right (by exact_mod_cast G.Mbound k) _) (by positivity)) l).trans hb
    obtain ⟨t,ht⟩ := native_three_grid_score_policy lam δ ζ u hu hlam hδ hz K
      (pureQuery (e j).1 (e j).2) G.M G.Mpos G.cut G.cutBounds g r hg ⟨hr.1,hr.2.le⟩
      hrbound m l T hl hcap h hh n a G.hi G.c G.countBound G.monotoneCenters G.centerBounds
      G.separatedCenters G.separatedGrids (fun w => G.coversTruth w.truth w.in_locus w.margin) B hβ
    refine ⟨t,?_⟩
    intro w
    have hw := ht w
    rw [queryScore_pure] at hw
    exact hw
  obtain ⟨tree,htree⟩ := native_full_from_score_trees lam δ ζ u K L δ0 τ R hlam hz hL hδ0 hτ hO34 hn e d htrees
  refine ⟨d*16,?_,tree,?_⟩
  · dsimp [d]
    push_cast
    change _ ≤ 48*(5*(n:ℝ)+2*(60/(-Real.log A)+1)*(8*Real.log ((Mmax:ℝ)+1)+1)+320*(-Real.log B)/(-Real.log A))
    push_cast at hcost
    nlinarith [hcost]
  · intro w
    have h := htree w
    dsimp [R] at h
    nlinarith [h]
#print axioms native_outer_from_public_covers
end
end O35Formal

