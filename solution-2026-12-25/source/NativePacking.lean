import OuterPublic
import OccupiedCells
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def NativePacking (lam : ℝ) (K : Set Model) (h : ℝ) (M : ℕ) : Prop :=
  ∃ m : Fin M → Model, (∀ i,m i∈K ∧ admissible lam (m i)) ∧
    ∀ i j,i≠j → h ≤ nativeModelDistance (m i) (m j)

/-- Uniform finite packing bound in the union of the original two physical
three-dimensional parameter cubes. -/
theorem nativePacking_finite (lam : ℝ) (K : Set Model) (h : ℝ) (hlam : 0 ≤ lam)
    (hh : 0 < h) (M : ℕ) (hpacking : NativePacking lam K h M) :
    M ≤ 2*(⌈1/h⌉₊+1)^3 := by
  classical
  obtain ⟨m,hm,hpack⟩ := hpacking
  let N := ⌈1/h⌉₊+1
  have hp (i : Fin M) : physicalTruth (m i) := admissible_truth lam _ hlam (hm i).2
  let code := fun (i : Fin M) (k : Fin 3) => ⌊(m i).theta k/h⌋₊
  have hcode (i : Fin M) (k : Fin 3) : code i k < N := by
    have he : (m i).theta k/h ≤ 1/h := (div_le_div_iff_of_pos_right hh).2 (hp i k).2
    have h' := Nat.floor_le_floor (he.trans (Nat.le_ceil (1/h:ℝ)))
    simp only [Nat.floor_natCast] at h'
    exact Nat.lt_succ_of_le h'
  let e := fun i : Fin M => (decide ((m i).graph=.xy),fun k : Fin 3 => (⟨code i k,hcode i k⟩ : Fin N))
  have he : Function.Injective e := by
    intro i j heq
    by_contra hne
    have hbit : decide ((m i).graph=.xy)=decide ((m j).graph=.xy) := congrArg Prod.fst heq
    have hg : (m i).graph=(m j).graph := by
      cases hgi : (m i).graph <;> cases hgj : (m j).graph <;> simp_all
    have hcoords (k : Fin 3) : code i k=code j k := congrArg (fun v => (v.2 k).val) heq
    have hclose (k : Fin 3) : |(m i).theta k-(m j).theta k| < h := by
      have h1 := (le_div_iff₀ hh).1 (Nat.floor_le (show 0 ≤ (m i).theta k/h by exact div_nonneg (hp i k).1 hh.le))
      have h2 := (le_div_iff₀ hh).1 (Nat.floor_le (show 0 ≤ (m j).theta k/h by exact div_nonneg (hp j k).1 hh.le))
      have h3 := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one ((m i).theta k/h))
      have h4 := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one ((m j).theta k/h))
      change (code i k:ℝ)*h ≤ (m i).theta k at h1
      change (code j k:ℝ)*h ≤ (m j).theta k at h2
      change (m i).theta k < ((code i k:ℝ)+1)*h at h3
      change (m j).theta k < ((code j k:ℝ)+1)*h at h4
      rw [hcoords k] at h1 h3
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have hp' := hpack i j hne
    rw [nativeModelDistance,if_pos hg] at hp'
    have ht : diam3 (m i).theta (m j).theta < h := by
      unfold diam3
      exact max_lt_iff.mpr ⟨hclose 0,max_lt_iff.mpr ⟨hclose 1,hclose 2⟩⟩
    exact (not_lt_of_ge hp') ht
  have h' := Fintype.card_le_of_injective e he
  simpa [Fintype.card_prod,Fintype.card_fun,N] using h'

theorem nativePacking_zero (lam : ℝ) (K : Set Model) (h : ℝ) :
    NativePacking lam K h 0 := by
  refine ⟨fun i => Fin.elim0 i,?_,?_⟩
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i

/-- The packing number is attained as a largest finite cardinality, with no
extra compactness or oracle assumptions beyond physical boundedness. -/
def nativePackingSize (lam : ℝ) (K : Set Model) (h : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (NativePacking lam K h) (2*(⌈1/h⌉₊+1)^3)

theorem nativePackingSize_attained (lam : ℝ) (K : Set Model) (h : ℝ) :
    NativePacking lam K h (nativePackingSize lam K h) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (nativePacking_zero lam K h)

theorem nativePackingSize_max (lam : ℝ) (K : Set Model) (h : ℝ)
    (hlam : 0 ≤ lam) (hh : 0 < h) (M : ℕ) (hpack : NativePacking lam K h M) :
    M ≤ nativePackingSize lam K h := by
  classical
  exact Nat.le_findGreatest (nativePacking_finite lam K h hlam hh M hpack) hpack

theorem nativePackingSize_pos (lam : ℝ) (K : Set Model) (h : ℝ)
    (hlam : 0 ≤ lam) (hh : 0 < h) (hn : ∃ m∈K,admissible lam m) :
    0 < nativePackingSize lam K h := by
  obtain ⟨m,hm,ha⟩ := hn
  apply (show 0 < 1 from by norm_num).trans_le
  apply nativePackingSize_max lam K h hlam hh 1
  refine ⟨fun _ => m,fun _ => ⟨hm,ha⟩,?_⟩
  intro i j hne
  exact (hne (Subsingleton.elim _ _)).elim

/-- Projection of a scalar score packing to actual admissible models:
native forward Lipschitz 4, so cardinality is bounded by native packing at
spacing h/4. Different graph labels remain distance one. -/
theorem native_scalar_packing_bound (lam : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hu : utilityAdmissible lam u) (q : Query) (h : ℝ)
    (hh : 0 < h ∧ h ≤ 4) :
    ScalarPackingBound ((fun m => queryScore (gap u) m q) '' {m | m∈K ∧ admissible lam m}) h
      (nativePackingSize lam K (h/4)) := by
  classical
  intro F hF hsep
  let e := F.orderIsoOfFin rfl
  have hrep : ∀ i : Fin F.card,∃ m, (m∈K ∧ admissible lam m) ∧
      queryScore (gap u) m q=(e i).val := by
    intro i
    exact hF _ (e i).property
  choose m hm he using hrep
  apply nativePackingSize_max lam K (h/4) hlam (by linarith [hh.1]) F.card
  refine ⟨m,hm,?_⟩
  intro i j hne
  have hsep' := hsep (e i).val (e i).property (e j).val (e j).property
    (fun he => hne (e.injective (Subtype.ext he)))
  rw [←he i,←he j] at hsep'
  by_cases hg : (m i).graph=(m j).graph
  · have hL := queryScore_truth_lipschitz (gap u) (m i) (m j) q
      (admissible_truth lam _ hlam (hm i).2) (admissible_truth lam _ hlam (hm j).2)
      (utility_gap_bounds lam u hu) hg _ (diam3_nonneg _ _) (coord_le_diam3 _ _)
    rw [nativeModelDistance,if_pos hg]
    linarith
  · rw [nativeModelDistance,if_neg hg]
    linarith [hh.2]

#print axioms nativePacking_finite
#print axioms nativePackingSize_attained
#print axioms nativePackingSize_max
#print axioms native_scalar_packing_bound
end
end O35Formal

