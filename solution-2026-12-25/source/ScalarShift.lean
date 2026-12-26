import OccupiedCells
import OrderedCoverStrong
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

structure ScalarShiftCover (S : Set ℝ) (h width offset : ℝ) (P n a : ℕ) where
  M : ℕ
  Mpos : 0 < M
  Mbound : M ≤ 2*P
  cut : ℕ → ℝ
  cutBounds : ∀ j,0 < j → j < M → -1 ≤ cut j ∧ cut j ≤ 1
  cutLattice : ∀ j, ∃ z : ℤ,cut j=scalarBoundary offset width z
  hi : ℕ → ℕ
  c : ℕ → ℕ → ℝ
  countBound : ∀ j,hi j ≤ 2^n
  monotoneCenters : ∀ j,Monotone (c j)
  centerBounds : ∀ j i,i < hi j → -1 ≤ c j i ∧ c j i ≤ 1
  separatedCenters : ∀ j i i',i < hi j-1 → i' < hi j-1 → i≠i' →
    h ≤ |(c j i+c j (i+1))/2-(c j i'+c j (i'+1))/2|
  coversScore : ∀ s∈S,∃ i < M,
    (∀ j,0 < j → j < M → (j ≤ i → cut j ≤ s) ∧ (i < j → s ≤ cut j)) ∧
    (∃ j < hi i,|s-c i j| ≤ h) ∧
    (∀ j < hi i,|s-c i j| ≤ h*(a:ℝ))

/-- Explicit ordered occupied coarse cells; fine covers remain within the
actual half-open cell. Quantitative cardinal control uses only genuine
separated score values, never the length of the whole intervening grid. -/
theorem scalar_shift_cover (S : Set ℝ) (h width offset : ℝ)
    (hh : 0 < h) (hw : h ≤ width) (hS : ∀ s∈S,-1 ≤ s ∧ s ≤ 1) (hn : S.Nonempty)
    (P n a : ℕ) (hP : ScalarPackingBound S h P) (hpow : P ≤ 2^n)
    (ha : width ≤ h*(a:ℝ)) :
    Nonempty (ScalarShiftCover S h width offset P n a) := by
  classical
  have hwp : 0 < width := hh.trans_le hw
  let F := occupiedCells S offset width
  let M := F.card
  have hM : 0 < M := Finset.card_pos.mpr (occupiedCells_nonempty hwp hS hn)
  have hMc : M ≤ 2*P := occupiedCells_card hwp hw hS P hP
  let e := F.orderIsoOfFin rfl
  let id := fun i : ℕ => if hi : i < M then (e ⟨i,hi⟩).val else 0
  have hid (i : ℕ) (hi : i < M) : id i=(e ⟨i,hi⟩).val := by simp [id,hi]
  have hmem (i : ℕ) (hi : i < M) : id i∈F := by rw [hid i hi]; exact (e ⟨i,hi⟩).property
  have horder (i j : ℕ) (hi : i < M) (hj : j < M) (hij : i < j) : id i < id j := by
    rw [hid i hi,hid j hj]
    exact e.strictMono (show (⟨i,hi⟩ : Fin M) < ⟨j,hj⟩ from hij)
  let cut := fun j => scalarBoundary offset width (id j)
  have hcutUp (j : ℕ) (hj : j < M) : cut j ≤ 1 := by
    obtain ⟨x,hx,heq⟩ := (occupiedCells_mem hwp hS _).1 (hmem j hj)
    have h := (scalarCell_bounds offset width x hwp).1
    rw [heq] at h
    exact h.trans (hS x hx).2
  have hcutLow (j : ℕ) (hj1 : 0 < j) (hj : j < M) : -1 ≤ cut j := by
    obtain ⟨x,hx,heq⟩ := (occupiedCells_mem hwp hS _).1 (hmem 0 hM)
    have h := (scalarCell_bounds offset width x hwp).2
    rw [heq] at h
    have h' := scalarBoundary_monotone offset width hwp.le (show id 0+1 ≤ id j from Int.add_one_le_iff.mpr (horder 0 j hM hj hj1))
    exact (hS x hx).1.trans (h.le.trans h')
  let S' := fun j : ℕ => {x | x∈S ∧ scalarCell offset width x=id j}
  have hfine (j : ℕ) : ∃ F : Finset ℝ,∃ c : ℕ→ℝ,
      (∀ x∈F,x∈S' j) ∧ (∀ x∈F,∀ y∈F,x≠y → h ≤ |x-y|) ∧ Monotone c ∧
      (∀ k < F.card,c k∈F) ∧ (∀ x∈S' j,∃ k < F.card,|x-c k| < h) ∧
      (∀ i < F.card-1,∀ k < F.card-1,i≠k → h ≤ |(c i+c (i+1))/2-(c k+c (k+1))/2|) :=
    scalar_ordered_cover_strong (S' j) h hh (fun x hx => hS x hx.1)
  choose F' c hsub hsep hc hcenter hcover hcutspace using hfine
  let hi := fun j => (F' j).card
  have hcount (j : ℕ) : hi j ≤ 2^n :=
    (hP (F' j) (fun x hx => (hsub j x hx).1) (hsep j)).trans hpow
  have hcb (j i : ℕ) (hi' : i < hi j) : -1 ≤ c j i ∧ c j i ≤ 1 :=
    hS _ (hsub j _ (hcenter j i hi')).1
  refine ⟨⟨M,hM,hMc,cut,fun j hj1 hj => ⟨hcutLow j hj1 hj,hcutUp j hj⟩,
    fun j => ⟨id j,rfl⟩,hi,c,hcount,hc,hcb,(fun j i k hi' hk hne => hcutspace j i hi' k hk hne),?_⟩⟩
  intro s hs
  have hsF : scalarCell offset width s∈F := (occupiedCells_mem hwp hS _).2 ⟨s,hs,rfl⟩
  let i := e.symm ⟨scalarCell offset width s,hsF⟩
  have hi' : i.val < M := i.isLt
  have hid' : id i.val=scalarCell offset width s := by rw [hid i.val hi']; simp [i]
  have hs' : s∈S' i.val := ⟨hs,hid'.symm⟩
  refine ⟨i.val,hi',?_,?_,?_⟩
  · intro j hj1 hj
    constructor
    · intro hji
      have hord : id j ≤ id i.val := by
        by_cases he : j=i.val
        · simp [he]
        · exact (horder j i.val hj hi' (by omega)).le
      have hb := scalarBoundary_monotone offset width hwp.le hord
      have h := (scalarCell_bounds offset width s hwp).1
      rw [←hid'] at h
      exact hb.trans h
    · intro hij
      have hord : id i.val+1 ≤ id j := Int.add_one_le_iff.mpr (horder i.val j hi' hj hij)
      have hb := scalarBoundary_monotone offset width hwp.le hord
      have h := (scalarCell_bounds offset width s hwp).2
      rw [←hid'] at h
      exact h.le.trans hb
  · obtain ⟨k,hk,hclose⟩ := hcover i.val s hs'
    exact ⟨k,hk,hclose.le⟩
  · intro k hk
    have hk' : c i.val k∈S' i.val := hsub i.val _ (hcenter i.val k hk)
    have h1 := scalarCell_bounds offset width s hwp
    have h2 := scalarCell_bounds offset width (c i.val k) hwp
    rw [←hid'] at h1
    rw [hk'.2] at h2
    unfold scalarBoundary at h1 h2
    push_cast at h1 h2
    apply abs_le.mpr
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
#print axioms scalar_shift_cover
end
end O35Formal

