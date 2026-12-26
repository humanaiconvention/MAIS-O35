import OrderedCover
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def scalarCell (offset width x : ℝ) : ℤ := ⌊(x-offset)/width⌋
def scalarBoundary (offset width : ℝ) (j : ℤ) : ℝ := offset+width*(j:ℝ)

theorem scalarCell_bounds (offset width x : ℝ) (hw : 0 < width) :
    scalarBoundary offset width (scalarCell offset width x) ≤ x ∧
      x < scalarBoundary offset width (scalarCell offset width x+1) := by
  have h1 := (le_div_iff₀ hw).1 (Int.floor_le ((x-offset)/width))
  have h2 := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one ((x-offset)/width))
  unfold scalarBoundary scalarCell
  push_cast
  constructor <;> linarith

theorem scalarBoundary_monotone (offset width : ℝ) (hw : 0 ≤ width) :
    Monotone (scalarBoundary offset width) := by
  intro i j hij
  unfold scalarBoundary
  have hcast : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
  linarith [mul_le_mul_of_nonneg_left hcast hw]

def occupiedCells (S : Set ℝ) (offset width : ℝ) : Finset ℤ := by
  classical
  exact (Finset.Icc (scalarCell offset width (-1)) (scalarCell offset width 1)).filter
    (fun j => ∃ x∈S, scalarCell offset width x=j)

theorem occupiedCells_mem {S : Set ℝ} {offset width : ℝ} (hw : 0 < width)
    (hS : ∀ s∈S,-1 ≤ s ∧ s ≤ 1) (j : ℤ) :
    j∈occupiedCells S offset width ↔ ∃ x∈S,scalarCell offset width x=j := by
  classical
  unfold occupiedCells
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨x,hx,rfl⟩
    refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,⟨x,hx,rfl⟩⟩
    · unfold scalarCell
      exact Int.floor_mono ((div_le_div_iff_of_pos_right hw).2 (by linarith [(hS x hx).1]))
    · unfold scalarCell
      exact Int.floor_mono ((div_le_div_iff_of_pos_right hw).2 (by linarith [(hS x hx).2]))

theorem occupiedCells_nonempty {S : Set ℝ} {offset width : ℝ} (hw : 0 < width)
    (hS : ∀ s∈S,-1 ≤ s ∧ s ≤ 1) (hn : S.Nonempty) :
    (occupiedCells S offset width).Nonempty := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨scalarCell offset width x,(occupiedCells_mem hw hS _).2 ⟨x,hx,rfl⟩⟩

/-- A finite scalar packing bound at public spacing h, used before the
native forward Lipschitz comparison yields it from physical packing. -/
def ScalarPackingBound (S : Set ℝ) (h : ℝ) (P : ℕ) : Prop :=
  ∀ F : Finset ℝ,(∀ x∈F,x∈S) →
    (∀ x∈F,∀ y∈F,x≠y → h ≤ |x-y|) → F.card ≤ P

theorem occupiedCells_card {S : Set ℝ} {offset width h : ℝ} (hw : 0 < width)
    (hwh : h ≤ width) (hS : ∀ s∈S,-1 ≤ s ∧ s ≤ 1)
    (P : ℕ) (hP : ScalarPackingBound S h P) :
    (occupiedCells S offset width).card ≤ 2*P := by
  classical
  let F := occupiedCells S offset width
  have hrep : ∀ j∈F,∃ x∈S,scalarCell offset width x=j :=
    fun j hj => (occupiedCells_mem hw hS j).1 hj
  let rep := fun j : ℤ => if hj : j∈F then Classical.choose (hrep j hj) else 0
  have hrep' (j : ℤ) (hj : j∈F) : rep j∈S ∧ scalarCell offset width (rep j)=j := by
    simpa [rep,hj] using Classical.choose_spec (hrep j hj)
  have hpart (G : Finset ℤ) (hG : G⊆F)
      (hpar : ∀ i∈G,∀ j∈G,i%2=j%2) : G.card ≤ P := by
    have hinj : Set.InjOn rep (G : Set ℤ) := by
      intro i hi j hj heq
      have h1 := (hrep' i (hG hi)).2
      have h2 := (hrep' j (hG hj)).2
      rw [heq,h2] at h1
      exact h1.symm
    have hsub : ∀ x∈G.image rep,x∈S := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (hrep' i (hG hi)).1
    have hgap (i j : ℤ) (hi : i∈G) (hj : j∈G) (hlt : i < j) : width ≤ rep j-rep i := by
      have hmod := hpar i hi j hj
      have h2 : i+2 ≤ j := by omega
      have h1 := scalarCell_bounds offset width (rep i) hw
      have h2' := scalarCell_bounds offset width (rep j) hw
      rw [(hrep' i (hG hi)).2] at h1
      rw [(hrep' j (hG hj)).2] at h2'
      unfold scalarBoundary at h1 h2'
      push_cast at h1
      have hcast : (i:ℝ)+2 ≤ (j:ℝ) := by exact_mod_cast h2
      nlinarith [h1.2,h2'.1,mul_le_mul_of_nonneg_left hcast hw.le]
    have hsep : ∀ x∈G.image rep,∀ y∈G.image rep,x≠y → h ≤ |x-y| := by
      rintro x hx y hy hne
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      have hn : i≠j := fun he => hne (congrArg rep he)
      by_cases hlt : i < j
      · have h := hgap i j hi hj hlt
        rw [abs_of_nonpos (by linarith : rep i-rep j ≤ 0)]
        linarith
      · have h := hgap j i hj hi (by omega)
        rw [abs_of_nonneg (by linarith : 0 ≤ rep i-rep j)]
        linarith
    have hh := hP (G.image rep) hsub hsep
    rwa [Finset.card_image_of_injOn hinj] at hh
  let G0 := F.filter (fun j => j%2=0)
  let G1 := F.filter (fun j => ¬j%2=0)
  have h0 : G0.card ≤ P := hpart G0 (Finset.filter_subset _ _) (by
    intro i hi j hj
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have h1 : G1.card ≤ P := hpart G1 (Finset.filter_subset _ _) (by
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    omega)
  have he : G0.card+G1.card=F.card := Finset.card_filter_add_card_filter_not _
  change F.card ≤ 2*P
  omega
#print axioms scalarCell_bounds
#print axioms occupiedCells_mem
#print axioms occupiedCells_card
end
end O35Formal

