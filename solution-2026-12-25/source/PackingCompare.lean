import NativePacking
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem nativeModelDistance_symm (m m' : Model) : nativeModelDistance m m'=nativeModelDistance m' m := by
  unfold nativeModelDistance
  by_cases h : m.graph=m'.graph
  · rw [if_pos h,if_pos h.symm]; exact diam3_symm _ _
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem nativePacking_maximal_cover (lam : ℝ) (K : Set Model) (R : ℝ)
    (hlam : 0 ≤ lam) (hR : 0 < R)
    (m : Fin (nativePackingSize lam K R) → Model)
    (hm : ∀ i,m i∈K ∧ admissible lam (m i))
    (hpack : ∀ i j,i≠j → R ≤ nativeModelDistance (m i) (m j)) :
    ∀ x∈K, admissible lam x → ∃ i,R>nativeModelDistance x (m i) := by
  classical
  intro x hx ha
  by_contra hnone
  push_neg at hnone
  let P := nativePackingSize lam K R
  let m' : Fin (P+1) → Model := Fin.snoc m x
  have hm' : ∀ i,m' i∈K ∧ admissible lam (m' i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [m',hx,ha]
    · simpa [m'] using hm j
  have hsep : ∀ i j,i≠j → R ≤ nativeModelDistance (m' i) (m' j) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro h; exact (h rfl).elim
      · intro _
        simpa [m'] using hnone j
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        simpa [m',nativeModelDistance_symm] using hnone i
      · intro hne
        have h' : i≠j := fun he => hne (congrArg Fin.castSucc he)
        simpa [m'] using hpack i j h'
  have h := nativePackingSize_max lam K R hlam hR (P+1) ⟨m',hm',hsep⟩
  change P+1 ≤ P at h
  omega

/-- Quantitative physical doubling comparison, within the original
three-coordinate graph chambers and their graph error one. No abstract
dimension or covering-number axiom is assumed. -/
theorem nativePacking_compare (lam : ℝ) (K : Set Model) (h R : ℝ)
    (hlam : 0 ≤ lam) (hh : 0 < h) (hR : 0 < R ∧ R ≤ 1) :
    nativePackingSize lam K h ≤ nativePackingSize lam K R*(⌈2*R/h⌉₊+1)^3 := by
  classical
  let P := nativePackingSize lam K h
  let Q := nativePackingSize lam K R
  let N := ⌈2*R/h⌉₊+1
  obtain ⟨m,hm,hpack⟩ := nativePackingSize_attained lam K h
  obtain ⟨c,hc,hcpack⟩ := nativePackingSize_attained lam K R
  have hrep : ∀ i : Fin P,∃ j : Fin Q, nativeModelDistance (m i) (c j) < R :=
    fun i => nativePacking_maximal_cover lam K R hlam hR.1 c hc hcpack (m i) (hm i).1 (hm i).2
  choose cl hcl using hrep
  have hg (i : Fin P) : (m i).graph=(c (cl i)).graph := by
    by_contra hne
    have h := hcl i
    rw [nativeModelDistance,if_neg hne] at h
    linarith [hR.2]
  have hdist (i : Fin P) (k : Fin 3) : |(m i).theta k-(c (cl i)).theta k| < R := by
    have h := hcl i
    rw [nativeModelDistance,if_pos (hg i)] at h
    exact (coord_le_diam3 _ _ k).trans_lt h
  let d := fun (i : Fin P) (k : Fin 3) => (m i).theta k-(c (cl i)).theta k+R
  have hd (i : Fin P) (k : Fin 3) : 0 < d i k ∧ d i k < 2*R := by
    have h := abs_lt.mp (hdist i k)
    dsimp [d]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  let code := fun i k => ⌊d i k/h⌋₊
  have hcode (i : Fin P) (k : Fin 3) : code i k < N := by
    have hh' := Nat.floor_le_floor (((div_le_div_iff_of_pos_right hh).2 (hd i k).2.le).trans (Nat.le_ceil (2*R/h:ℝ)))
    simp only [Nat.floor_natCast] at hh'
    exact Nat.lt_succ_of_le hh'
  let e := fun i : Fin P => (cl i,fun k : Fin 3 => (⟨code i k,hcode i k⟩ : Fin N))
  have he : Function.Injective e := by
    intro i j heq
    by_contra hne
    have hcEq : cl i=cl j := congrArg Prod.fst heq
    have hgEq : (m i).graph=(m j).graph := by
      rw [hg i,hg j,hcEq]
    have hcoords (k : Fin 3) : code i k=code j k := congrArg (fun v => (v.2 k).val) heq
    have hclose (k : Fin 3) : |(m i).theta k-(m j).theta k| < h := by
      have h1 := (le_div_iff₀ hh).1 (Nat.floor_le (show 0 ≤ d i k/h by exact div_nonneg (hd i k).1.le hh.le))
      have h2 := (le_div_iff₀ hh).1 (Nat.floor_le (show 0 ≤ d j k/h by exact div_nonneg (hd j k).1.le hh.le))
      have h3 := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (d i k/h))
      have h4 := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (d j k/h))
      change (code i k:ℝ)*h ≤ d i k at h1
      change (code j k:ℝ)*h ≤ d j k at h2
      change d i k < ((code i k:ℝ)+1)*h at h3
      change d j k < ((code j k:ℝ)+1)*h at h4
      rw [hcoords k] at h1 h3
      dsimp [d] at h1 h2 h3 h4
      rw [hcEq] at h1 h3
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have hp' := hpack i j hne
    rw [nativeModelDistance,if_pos hgEq] at hp'
    have ht : diam3 (m i).theta (m j).theta < h := by
      unfold diam3
      exact max_lt_iff.mpr ⟨hclose 0,max_lt_iff.mpr ⟨hclose 1,hclose 2⟩⟩
    exact (not_lt_of_ge hp') ht
  have h' := Fintype.card_le_of_injective e he
  simpa [Fintype.card_prod,Fintype.card_fun,P,Q,N] using h'

#print axioms nativePacking_maximal_cover
#print axioms nativePacking_compare
end
end O35Formal

