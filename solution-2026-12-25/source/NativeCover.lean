import NativePacking
import ScalarShift
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem shifted_lattice_separation (width : ℝ) (hw : 0 < width)
    (k k' : Fin 3) (hne : k≠k') (i j : ℤ) :
    width/3 ≤ |scalarBoundary (width*(k.val:ℝ)/3) width i-
      scalarBoundary (width*(k'.val:ℝ)/3) width j| := by
  let z : ℤ := (k.val:ℤ)-(k'.val:ℤ)+3*(i-j)
  have hne' : k.val≠k'.val := fun h => hne (Fin.ext h)
  have hz : z≠0 := by
    dsimp [z]
    have h1 := k.isLt
    have h2 := k'.isLt
    omega
  have hab : 1 ≤ |(z:ℝ)| := by
    by_cases h : 0 ≤ z
    · have h1 : (1:ℤ) ≤ z := by omega
      rw [abs_of_nonneg (by exact_mod_cast h : 0 ≤ (z:ℝ))]
      exact_mod_cast h1
    · have h1 : z ≤ -1 := by omega
      rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge h) : (z:ℝ) ≤ 0)]
      have hh : (z:ℝ) ≤ -1 := by exact_mod_cast h1
      linarith
  have he : scalarBoundary (width*(k.val:ℝ)/3) width i-
      scalarBoundary (width*(k'.val:ℝ)/3) width j=(width/3)*(z:ℝ) := by
    dsimp [scalarBoundary,z]
    push_cast
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ width/3)]
  nlinarith [mul_le_mul_of_nonneg_left hab (show 0 ≤ width/3 by positivity)]

/-- Existence of the full public geometry invoked in the checked native
outer compiler. All occupied-cell counts are controlled by the genuine
native physical packing number, with no discretization of K itself. -/
theorem native_public_cover_exists (lam : ℝ) (u : Utility) (K : Set Model) (q : Query)
    (hlam : 0 ≤ lam) (hu : utilityAdmissible lam u) (hn : ∃ model∈K,admissible lam model)
    (h width : ℝ) (hh : 0 < h ∧ h ≤ 4) (hw : h ≤ width)
    (n a : ℕ) (hpow : nativePackingSize lam K (h/4) ≤ 2^n) (ha : width ≤ h*(a:ℝ)) :
    Nonempty (PublicScoreCover lam u K q h (width/6) n a (2*nativePackingSize lam K (h/4))) := by
  classical
  let S := (fun m => queryScore (gap u) m q) '' {m | m∈K ∧ admissible lam m}
  let P := nativePackingSize lam K (h/4)
  have hS : ∀ s∈S,-1 ≤ s ∧ s ≤ 1 := by
    rintro s ⟨m,hm,rfl⟩
    exact abs_le.mp (queryScore_bound (gap u) m q (admissible_truth lam _ hlam hm.2) (utility_gap_bounds lam u hu))
  have hSn : S.Nonempty := by
    obtain ⟨m,hm,hadm⟩ := hn
    exact ⟨queryScore (gap u) m q,⟨m,⟨hm,hadm⟩,rfl⟩⟩
  have hp : ScalarPackingBound S h P := native_scalar_packing_bound lam u K hlam hu q h hh
  have hG (k : Fin 3) : Nonempty (ScalarShiftCover S h width (width*(k.val:ℝ)/3) P n a) :=
    scalar_shift_cover S h width _ hh.1 hw hS hSn P n a hp hpow ha
  let G := fun k => Classical.choice (hG k)
  refine ⟨⟨fun k => (G k).M,fun k => (G k).Mpos,fun k => (G k).Mbound,
    fun k => (G k).cut,fun k => (G k).cutBounds,fun k => (G k).hi,fun k => (G k).c,
    fun k => (G k).countBound,fun k => (G k).monotoneCenters,
    fun k => (G k).centerBounds,fun k => (G k).separatedCenters,?_,?_⟩⟩
  · intro k k' hne j j' _ _ _ _
    obtain ⟨i,hi⟩ := (G k).cutLattice j
    obtain ⟨i',hi'⟩ := (G k').cutLattice j'
    rw [hi,hi']
    have ht := shifted_lattice_separation width (hh.1.trans_le hw) k k' hne i i'
    linarith
  · intro model hm hmod k
    exact (G k).coversScore _ ⟨model,⟨hm,hmod⟩,rfl⟩

/-- Global occupied-center arrays for the branch where coarse search is
unnecessary. This includes exact zero-noise positive-regret recovery. -/
theorem native_global_cover_exists (lam : ℝ) (u : Utility) (K : Set Model) (q : Query)
    (hlam : 0 ≤ lam) (hu : utilityAdmissible lam u) (h : ℝ) (hh : 0 < h ∧ h ≤ 4)
    (n a : ℕ) (hpow : nativePackingSize lam K (h/4) ≤ 2^n) (ha : 2 ≤ h*(a:ℝ)) :
    ∃ M : ℕ,∃ c : ℕ → ℝ,M ≤ 2^n ∧ Monotone c ∧
      (∀ i < M,-1 ≤ c i ∧ c i ≤ 1) ∧
      (∀ i < M-1,∀ j < M-1,i≠j → h ≤ |(c i+c (i+1))/2-(c j+c (j+1))/2|) ∧
      (∀ model∈K,admissible lam model → ∃ i < M,|queryScore (gap u) model q-c i| ≤ h) ∧
      (∀ model∈K,admissible lam model → ∀ i < M,|queryScore (gap u) model q-c i| ≤ h*(a:ℝ)) := by
  classical
  let S := (fun m => queryScore (gap u) m q) '' {m | m∈K ∧ admissible lam m}
  have hS : ∀ s∈S,-1 ≤ s ∧ s ≤ 1 := by
    rintro s ⟨m,hm,rfl⟩
    exact abs_le.mp (queryScore_bound (gap u) m q (admissible_truth lam _ hlam hm.2) (utility_gap_bounds lam u hu))
  obtain ⟨F,c,hF,hsep,hc,hmem,hcov,hmids⟩ := scalar_ordered_cover_strong S h hh.1 hS
  have hpack := native_scalar_packing_bound lam u K hlam hu q h hh F hF hsep
  refine ⟨F.card,c,hpack.trans hpow,hc,fun i hi => hS _ (hF _ (hmem i hi)),hmids,?_,?_⟩
  · intro model hm hmod
    obtain ⟨i,hi,hclose⟩ := hcov (queryScore (gap u) model q) ⟨model,⟨hm,hmod⟩,rfl⟩
    exact ⟨i,hi,hclose.le⟩
  · intro model hm hmod i hi
    have hs := hS (queryScore (gap u) model q) ⟨model,⟨hm,hmod⟩,rfl⟩
    have hc := hS (c i) (hF _ (hmem i hi))
    have h1 : -2 ≤ queryScore (gap u) model q-c i := by linarith [hs.1,hc.2]
    have h2 : queryScore (gap u) model q-c i ≤ 2 := by linarith [hs.2,hc.1]
    exact (abs_le.mpr ⟨h1,h2⟩).trans ha

#print axioms shifted_lattice_separation
#print axioms native_public_cover_exists
#print axioms native_global_cover_exists
end
end O35Formal

