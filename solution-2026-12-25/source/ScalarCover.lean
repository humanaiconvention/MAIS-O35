import SeparatedCharge
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Every bounded subset of the original scalar score range, even a
half-open coarse cell, has a finite maximal separated cover. No closedness
of an occupied cell or infinitesimal query idealization is needed. -/
theorem scalar_separated_cover (S : Set ℝ) (h : ℝ) (hh : 0 < h)
    (hS : ∀ s∈S,-1 ≤ s ∧ s ≤ 1) :
    ∃ F : Finset ℝ, (∀ x∈F,x∈S) ∧
      (∀ x∈F,∀ y∈F,x≠y → h ≤ |x-y|) ∧
      (∀ s∈S,∃ x∈F,|s-x| < h) := by
  classical
  let N := ⌈2/h⌉₊+1
  let P := fun F : Finset ℝ => (∀ x∈F,x∈S) ∧ (∀ x∈F,∀ y∈F,x≠y → h ≤ |x-y|)
  have hcard (F : Finset ℝ) (hF : P F) : F.card ≤ N := by
    let b := fun s : ℝ => ⌊(s+1)/h⌋₊
    have hinj : Set.InjOn b (F : Set ℝ) := by
      intro x hx y hy hb
      by_contra hne
      have h1 := Nat.floor_le (show 0 ≤ (x+1)/h by exact div_nonneg (by linarith [(hS x (hF.1 x hx)).1]) hh.le)
      have h2 := Nat.floor_le (show 0 ≤ (y+1)/h by exact div_nonneg (by linarith [(hS y (hF.1 y hy)).1]) hh.le)
      have h3 := Nat.lt_floor_add_one ((x+1)/h)
      have h4 := Nat.lt_floor_add_one ((y+1)/h)
      change (b x:ℝ) ≤ (x+1)/h at h1
      change (b y:ℝ) ≤ (y+1)/h at h2
      change (x+1)/h < (b x:ℝ)+1 at h3
      change (y+1)/h < (b y:ℝ)+1 at h4
      rw [hb] at h1 h3
      have h1' := (le_div_iff₀ hh).1 h1
      have h2' := (le_div_iff₀ hh).1 h2
      have h3' := (div_lt_iff₀ hh).1 h3
      have h4' := (div_lt_iff₀ hh).1 h4
      have ht : |x-y| < h := abs_lt.mpr ⟨by linarith,by linarith⟩
      exact (not_lt_of_ge (hF.2 x hx y hy hne)) ht
    have hsub : F.image b ⊆ range N := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
      have hs := (hS x (hF.1 x hx)).2
      have hd : (x+1)/h ≤ 2/h := (div_le_div_iff_of_pos_right hh).2 (by linarith)
      have hbnd := Nat.floor_le_floor (hd.trans (Nat.le_ceil (2/h:ℝ)))
      exact Finset.mem_range.mpr (by
        simp only [Nat.floor_natCast] at hbnd
        change b x ≤ ⌈2/h⌉₊ at hbnd
        dsimp [N]; omega)
    have h := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj,Finset.card_range] at h
  let Q := fun m : ℕ => ∃ F : Finset ℝ,P F ∧ F.card=m
  have hzero : Q 0 := ⟨∅,by simp [P],by simp⟩
  let m := Nat.findGreatest Q N
  have hm := Nat.findGreatest_spec (show 0 ≤ N by omega) hzero
  change Q m at hm
  obtain ⟨F,hF,hFm⟩ := hm
  refine ⟨F,hF.1,hF.2,?_⟩
  intro s hs
  by_contra hnone
  push_neg at hnone
  have hnot : s∉F := by
    intro hin
    have h := hnone s hin
    rw [sub_self,abs_zero] at h
    linarith
  have hins : P (insert s F) := by
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hs
      · exact hF.1 x hx
    · intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with hxe|hxF
      · subst x
        rcases Finset.mem_insert.mp hy with hye|hyF
        · subst y; exact (hne rfl).elim
        · exact hnone y hyF
      · rcases Finset.mem_insert.mp hy with hye|hyF
        · subst y; rw [abs_sub_comm]; exact hnone x hxF
        · exact hF.2 x hxF y hyF hne
  have hnewcard : (insert s F).card=m+1 := by rw [Finset.card_insert_of_notMem hnot,hFm]
  have hN : m+1 ≤ N := by simpa [hnewcard] using hcard (insert s F) hins
  have hq : Q (m+1) := ⟨insert s F,hins,hnewcard⟩
  have hcontra := Nat.le_findGreatest hN hq
  change m+1 ≤ m at hcontra
  omega
#print axioms scalar_separated_cover
end
end O35Formal

