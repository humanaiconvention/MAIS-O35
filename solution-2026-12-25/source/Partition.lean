import Arc
import Mathlib.Order.ConditionallyCompleteLattice.Basic
open Set
namespace O35Formal
noncomputable section

def acquisitionCut (C : ℝ → ℝ) (T : ℝ) (j : ℕ) : ℝ :=
  sSup ({t | t ∈ Icc 0 T ∧ C t ≤ (j:ℝ)/2} ∪ {0})

theorem acquisitionCut_mem (C : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (j : ℕ) :
    acquisitionCut C T j ∈ Icc 0 T := by
  have hB : BddAbove ({t | t ∈ Icc 0 T ∧ C t ≤ (j:ℝ)/2} ∪ {0}) := by
    refine ⟨T,?_⟩
    rintro t (ht|ht)
    · exact ht.1.2
    · simp at ht; simpa [ht] using hT
  constructor
  · exact le_csSup hB (Or.inr rfl)
  · apply csSup_le (show ({t | t ∈ Icc 0 T ∧ C t ≤ (j:ℝ)/2} ∪ {0}).Nonempty from ⟨0,Or.inr rfl⟩)
    rintro t (ht|ht)
    · exact ht.1.2
    · simp at ht; simpa [ht] using hT

theorem acquisitionCut_mono (C : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    Monotone (acquisitionCut C T) := by
  intro i j hij
  unfold acquisitionCut
  apply csSup_le_csSup
  · refine ⟨T,?_⟩
    rintro t (ht|ht)
    · exact ht.1.2
    · simp at ht; simpa [ht] using hT
  · exact ⟨0,Or.inr rfl⟩
  · rintro t (ht|ht)
    · exact Or.inl ⟨ht.1,ht.2.trans (by have h : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
                                        linarith)⟩
    · exact Or.inr ht

theorem acquisitionCut_zero (C : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hC : ∀ t ∈ Icc 0 T, t ≤ C t) :
    acquisitionCut C T 0 = 0 := by
  apply le_antisymm _ (acquisitionCut_mem C T hT 0).1
  unfold acquisitionCut
  apply csSup_le (show ({t | t ∈ Icc 0 T ∧ C t ≤ ((0:ℕ):ℝ)/2} ∪ {0}).Nonempty from ⟨0,Or.inr rfl⟩)
  rintro t (ht|ht)
  · have h := hC t ht.1
    have ht2 := ht.2
    norm_num at ht2
    linarith
  · simp at ht; rw [ht]

theorem acquisitionCut_end (C : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (hC : C T ≤ (n:ℝ)/2) :
    acquisitionCut C T n = T := by
  apply le_antisymm (acquisitionCut_mem C T hT n).2
  unfold acquisitionCut
  apply le_csSup
  · refine ⟨T,?_⟩
    rintro t (ht|ht)
    · exact ht.1.2
    · simp at ht; simpa [ht] using hT
  · exact Or.inl ⟨⟨hT,le_rfl⟩,hC⟩

/-- Open-interior bins never count jumps at shared endpoints. The cumulative
clock may be discontinuous; the use of a supremum gives exactly the
appropriate cut on either side of a jump. -/
theorem acquisitionCut_bin (C : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hC : MonotoneOn C (Icc 0 T)) (j : ℕ) (t : ℝ)
    (hleft : acquisitionCut C T j < t)
    (hright : t < acquisitionCut C T (j+1)) :
    (j:ℝ)/2 < C t ∧ C t ≤ ((j+1:ℕ):ℝ)/2 := by
  have ht : t ∈ Icc 0 T := ⟨(acquisitionCut_mem C T hT j).1.trans hleft.le,
    hright.le.trans (acquisitionCut_mem C T hT (j+1)).2⟩
  constructor
  · by_contra! h
    have hB : BddAbove ({r | r ∈ Icc 0 T ∧ C r ≤ (j:ℝ)/2} ∪ {0}) := by
      refine ⟨T,?_⟩
      rintro r (hr|hr)
      · exact hr.1.2
      · simp at hr; simpa [hr] using hT
    have hle : t ≤ acquisitionCut C T j := le_csSup hB (Or.inl ⟨ht,h⟩)
    exact (not_le_of_gt hleft) hle
  · unfold acquisitionCut at hright
    obtain ⟨r,hr,htr⟩ := exists_lt_of_lt_csSup
      (show ({r | r ∈ Icc 0 T ∧ C r ≤ ((j+1:ℕ):ℝ)/2} ∪ {0}).Nonempty from ⟨0,Or.inr rfl⟩) hright
    rcases hr with hr|hr
    · exact (hC ht hr.1 htr.le).trans hr.2
    · simp at hr
      linarith [ht.1]

#print axioms acquisitionCut_mem
#print axioms acquisitionCut_mono
#print axioms acquisitionCut_zero
#print axioms acquisitionCut_end
#print axioms acquisitionCut_bin
end
end O35Formal
