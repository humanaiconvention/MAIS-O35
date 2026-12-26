import Arc
open Set
namespace O35Formal
noncomputable section

def arcOsc (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (f '' Ioo a b) - sInf (f '' Ioo a b)

theorem arcOsc_nonneg (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hU : BddAbove (f '' Ioo a b)) (hL : BddBelow (f '' Ioo a b)) :
    0 ≤ arcOsc f a b := by
  have hm : (a+b)/2 ∈ Ioo a b := ⟨by linarith,by linarith⟩
  unfold arcOsc
  exact sub_nonneg.mpr ((csInf_le hL (mem_image_of_mem f hm)).trans (le_csSup hU (mem_image_of_mem f hm)))

theorem arcOsc_diff (f : ℝ → ℝ) (a b s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hU : BddAbove (f '' Ioo a b)) (hL : BddBelow (f '' Ioo a b)) :
    f t-f s ≤ arcOsc f a b := by
  unfold arcOsc
  linarith [csInf_le hL (mem_image_of_mem f hs),le_csSup hU (mem_image_of_mem f ht)]

/-- Cumulative clock bins bound the sum of time and both oscillations,
rather than merely bounding each separately. -/
theorem arcOsc_budget (A V : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hA : MonotoneOn A (Ioo a b)) (hV : MonotoneOn V (Ioo a b))
    (hAU : BddAbove (A '' Ioo a b)) (hAL : BddBelow (A '' Ioo a b))
    (hVU : BddAbove (V '' Ioo a b)) (hVL : BddBelow (V '' Ioo a b))
    (hclock : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t →
      (t-s)+(A t-A s)+(V t-V s) ≤ 1/2) :
    b-a+arcOsc A a b+arcOsc V a b ≤ 1/2 := by
  apply le_of_forall_pos_le_add
  intro e he
  have he8 : 0 < e/8 := by positivity
  let τ := min (e/8) ((b-a)/4)
  have hτ : 0 < τ := lt_min he8 (by linarith)
  have hτe : τ ≤ e/8 := min_le_left _ _
  have hτh : τ ≤ (b-a)/4 := min_le_right _ _
  have ha : a+τ ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have hb : b-τ ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have hne : (Ioo a b).Nonempty := ⟨a+τ,ha⟩
  obtain ⟨la,⟨sa,hsa,rfl⟩,hla⟩ := exists_lt_of_csInf_lt (hne.image A) (show sInf (A '' Ioo a b) < sInf (A '' Ioo a b)+e/8 by linarith)
  obtain ⟨ua,⟨ta,hta,rfl⟩,hua⟩ := exists_lt_of_lt_csSup (hne.image A) (show sSup (A '' Ioo a b)-e/8 < sSup (A '' Ioo a b) by linarith)
  obtain ⟨lv,⟨sv,hsv,rfl⟩,hlv⟩ := exists_lt_of_csInf_lt (hne.image V) (show sInf (V '' Ioo a b) < sInf (V '' Ioo a b)+e/8 by linarith)
  obtain ⟨uv,⟨tv,htv,rfl⟩,huv⟩ := exists_lt_of_lt_csSup (hne.image V) (show sSup (V '' Ioo a b)-e/8 < sSup (V '' Ioo a b) by linarith)
  let s := min (a+τ) (min sa sv)
  let t := max (b-τ) (max ta tv)
  have hs : s ∈ Ioo a b := by
    dsimp [s]
    exact ⟨lt_min ha.1 (lt_min hsa.1 hsv.1),(min_le_left _ _).trans_lt ha.2⟩
  have ht : t ∈ Ioo a b := by
    dsimp [t]
    exact ⟨hb.1.trans_le (le_max_left _ _),max_lt hb.2 (max_lt hta.2 htv.2)⟩
  have hs0 : s ≤ a+τ := min_le_left _ _
  have ht0 : b-τ ≤ t := le_max_left _ _
  have hst : s ≤ t := by linarith
  have hAs : A s ≤ A sa := hA hs hsa ((min_le_right _ _).trans (min_le_left _ _))
  have hAt : A ta ≤ A t := hA hta ht ((le_max_left _ _).trans (le_max_right _ _))
  have hVs : V s ≤ V sv := hV hs hsv ((min_le_right _ _).trans (min_le_right _ _))
  have hVt : V tv ≤ V t := hV htv ht ((le_max_right _ _).trans (le_max_right _ _))
  have h := hclock s hs t ht hst
  unfold arcOsc
  linarith

#print axioms arcOsc_nonneg
#print axioms arcOsc_diff
#print axioms arcOsc_budget
end
end O35Formal
