import ScalarCover
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Enumerate the maximal separated cover in sorted physical score order,
padding only the mathematical array at 1, not the actual rank tree. -/
theorem scalar_ordered_cover_strong (S : Set ℝ) (h : ℝ) (hh : 0 < h)
    (hS : ∀ s∈S,-1 ≤ s ∧ s ≤ 1) :
    ∃ F : Finset ℝ, ∃ c : ℕ → ℝ,
      (∀ x∈F,x∈S) ∧ (∀ x∈F,∀ y∈F,x≠y → h≤|x-y|) ∧ Monotone c ∧
      (∀ j < F.card,c j∈F) ∧
      (∀ x∈S,∃ j < F.card,|x-c j| < h) ∧
      (∀ i < F.card-1,∀ j < F.card-1,i≠j →
        h ≤ |(c i+c (i+1))/2-(c j+c (j+1))/2|) := by
  classical
  obtain ⟨F,hF,hsep,hcov⟩ := scalar_separated_cover S h hh hS
  let e := F.orderIsoOfFin rfl
  let c := fun j : ℕ => if hj : j < F.card then (e ⟨j,hj⟩).val else 1
  have hc (j : ℕ) (hj : j < F.card) : c j=(e ⟨j,hj⟩).val := by simp [c,hj]
  have hmem (j : ℕ) (hj : j < F.card) : c j∈F := by rw [hc j hj]; exact (e ⟨j,hj⟩).property
  have hmono : Monotone c := by
    intro i j hij
    by_cases hj : j < F.card
    · have hi : i < F.card := hij.trans_lt hj
      rw [hc i hi,hc j hj]
      exact e.monotone (show (⟨i,hi⟩ : Fin F.card) ≤ ⟨j,hj⟩ from hij)
    · have h : c j=1 := by simp [c,hj]
      rw [h]
      by_cases hi : i < F.card
      · exact (hS (c i) (hF _ (hmem i hi))).2
      · simp [c,hi]
  have hstrict (i j : ℕ) (hi : i < F.card) (hj : j < F.card) (hij : i < j) :
      h ≤ c j-c i := by
    have ht : c i < c j := by
      rw [hc i hi,hc j hj]
      exact e.strictMono (show (⟨i,hi⟩ : Fin F.card) < ⟨j,hj⟩ from hij)
    have hsep' := hsep (c j) (hmem j hj) (c i) (hmem i hi) ht.ne'
    simpa [abs_of_nonneg (sub_nonneg.mpr ht.le)] using hsep'
  refine ⟨F,c,hF,hsep,hmono,hmem,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hclose⟩ := hcov x hx
    let j := e.symm ⟨y,hy⟩
    refine ⟨j.val,j.isLt,?_⟩
    have he : c j.val=y := by rw [hc j.val j.isLt]; simp [j]
    rwa [he]
  · intro i hi j hj hne
    by_cases hij : i < j
    · have h1 := hstrict i j (by omega) (by omega) hij
      have h2 := hstrict (i+1) (j+1) (by omega) (by omega) (by omega)
      have hh' : (c i+c (i+1))/2-(c j+c (j+1))/2 ≤ 0 := by linarith
      rw [abs_of_nonpos hh']; linarith
    · have hji : j < i := by omega
      have h1 := hstrict j i (by omega) (by omega) hji
      have h2 := hstrict (j+1) (i+1) (by omega) (by omega) (by omega)
      have hh' : 0 ≤ (c i+c (i+1))/2-(c j+c (j+1))/2 := by linarith
      rw [abs_of_nonneg hh']; linarith

#print axioms scalar_ordered_cover_strong
end
end O35Formal

