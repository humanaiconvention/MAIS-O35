import MajorityCut
import RankChargeSum
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem invSquare_telescoping (k : ℕ) :
  1/((k:ℝ)+1)^2 ≤ 2*(1/((k:ℝ)+1)-1/((k:ℝ)+2)) := by
  have h1 : 0 < (k:ℝ)+1 := by positivity
  have h2 : 0 < (k:ℝ)+2 := by positivity
  have he : 1/((k:ℝ)+1)-1/((k:ℝ)+2) = 1/(((k:ℝ)+1)*((k:ℝ)+2)) := by
    field_simp <;> ring
  rw [he]
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem invSquare_sum_range (m : ℕ) :
    (∑ k ∈ range m, 1/((k:ℝ)+1)^2) ≤ 2*(1-1/((m:ℝ)+1)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    have h := invSquare_telescoping m
    push_cast
    rw [show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
    linarith

/-- A uniform bound on the entire signed-distance acquisition charge of
separated midpoints. The estimate holds for any finite subset, not just a
uniform grid. There are at most two cuts at each normalized distance bucket. -/
theorem separated_charge_sum {I : Type} [DecidableEq I]
    (S : Finset I) (c charge : I → ℝ) (s h ζ B : ℝ) (m : ℕ)
    (hh : 0 < h) (hz : 0 ≤ ζ) (hB : 0 ≤ B)
    (hspace : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → h ≤ |c i-c j|)
    (hrange : ∀ i ∈ S, |c i-s| ≤ h*(m:ℝ))
    (hnear : ∀ i ∈ S, charge i ≤ 2*|c i-s|)
    (hfar : ∀ i ∈ S, h ≤ |c i-s| →
      charge i ≤ 80*(ζ^3*|c i-s|+B^3/|c i-s|^2)) :
    (∑ i ∈ S, charge i) ≤ 4*h+160*ζ^3*h*(m:ℝ)^2+320*B^3/h^2 := by
  classical
  let d := fun i => |c i-s|
  let b := fun i => ⌊d i/h⌋₊
  have hbLo (i : I) : (b i:ℝ) ≤ d i/h := Nat.floor_le (by dsimp [d]; positivity)
  have hbHi (i : I) : d i/h < (b i:ℝ)+1 := Nat.lt_floor_add_one _
  have hb (i : I) (hi : i∈S) : b i ≤ m := by
    have h := Nat.floor_le_floor ((div_le_iff₀ hh).2 (by simpa [d,mul_comm] using hrange i hi))
    simpa [b] using h
  let e := fun i => (decide (c i ≤ s), b i)
  have he : Set.InjOn e (S : Set I) := by
    intro i hi j hj heq
    by_contra hne
    have hbool : decide (c i ≤ s)=decide (c j ≤ s) := congrArg Prod.fst heq
    have hbucket : b i=b j := congrArg Prod.snd heq
    have hlowi := hbLo i
    have hhighi := hbHi i
    have hlowj := hbLo j
    have hhighj := hbHi j
    rw [hbucket] at hlowi hhighi
    have h1 := (le_div_iff₀ hh).1 hlowi
    have h2 := (div_lt_iff₀ hh).1 hhighi
    have h3 := (le_div_iff₀ hh).1 hlowj
    have h4 := (div_lt_iff₀ hh).1 hhighj
    have hdist := hspace i hi j hj hne
    by_cases hci : c i ≤ s
    · have hcj : c j ≤ s := by simpa [hci] using hbool.symm
      dsimp [d] at h1 h2 h3 h4
      rw [abs_of_nonpos (sub_nonpos.mpr hci)] at h1 h2
      rw [abs_of_nonpos (sub_nonpos.mpr hcj)] at h3 h4
      have hh' : |c i-c j| < h := abs_lt.mpr ⟨by linarith,by linarith⟩
      linarith
    · have hcj : ¬ c j ≤ s := by simpa [hci] using hbool.symm
      dsimp [d] at h1 h2 h3 h4
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hci))] at h1 h2
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hcj))] at h3 h4
      have hh' : |c i-c j| < h := abs_lt.mpr ⟨by linarith,by linarith⟩
      linarith
  let f := fun k : ℕ => if k=0 then 2*h else 80*(ζ^3*h*(m:ℝ)+B^3/h^2/(k:ℝ)^2)
  have hf : ∀ k, 0 ≤ f k := by
    intro k
    dsimp [f]
    split <;> positivity
  have hc (i : I) (hi : i∈S) : charge i ≤ f (b i) := by
    by_cases h0 : b i=0
    · have h := hbHi i
      rw [h0,Nat.cast_zero,zero_add] at h
      have hlt := (div_lt_iff₀ hh).1 h
      have hn := hnear i hi
      change charge i ≤ 2*d i at hn
      simp [f,h0]
      linarith
    · have hk : 0 < (b i:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      have hk1 : 1 ≤ (b i:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
      have hlow := (le_div_iff₀ hh).1 (hbLo i)
      have hhd : h ≤ d i := by nlinarith
      have hd : 0 < d i := hh.trans_le hhd
      have hr := hfar i hi hhd
      change charge i ≤ 80*(ζ^3*d i+B^3/(d i)^2) at hr
      have hA := mul_le_mul_of_nonneg_left (hrange i hi) (pow_nonneg hz 3)
      have hsq : (h*(b i:ℝ))^2 ≤ (d i)^2 := by
        apply pow_le_pow_left₀ (by positivity)
        simpa [mul_comm] using hlow
      have hden : 0 < (h*(b i:ℝ))^2 := by positivity
      have hInv := div_le_div_of_nonneg_left (pow_nonneg hB 3) hden hsq
      have heq : B^3/(h*(b i:ℝ))^2 = B^3/h^2/(b i:ℝ)^2 := by field_simp <;> ring
      rw [heq] at hInv
      simp [f,h0]
      dsimp [d] at *
      nlinarith
  have hsubset : S.image e ⊆ (Finset.univ : Finset Bool) ×ˢ range (m+1) := by
    intro z hz'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz'
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hb i hi))⟩
  have hsum : (∑ k ∈ range (m+1), f k) ≤ 2*h+80*(ζ^3*h*(m:ℝ)^2+2*B^3/h^2) := by
    rw [Finset.sum_range_succ']
    simp only [f,if_pos rfl,Nat.succ_ne_zero,if_false,Nat.cast_succ]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have htel := invSquare_sum_range m
    have hh' : (∑ k ∈ range m, (((k:ℝ)+1)^2)⁻¹) ≤ 2 := by
      simp_rw [one_div] at htel
      linarith [inv_nonneg.mpr (show 0≤(m:ℝ)+1 by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hh' (show 0≤B^3*(h^2)⁻¹ by positivity)
    nlinarith
  calc
    _ ≤ ∑ i ∈ S, f (b i) := Finset.sum_le_sum hc
    _ = ∑ z ∈ S.image e, f z.2 := by
      rw [Finset.sum_image he]
    _ ≤ ∑ z ∈ (Finset.univ : Finset Bool) ×ˢ range (m+1), f z.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun z _ _ => hf z.2)
    _ = 2*(∑ k ∈ range (m+1), f k) := by
      rw [Finset.sum_product]
      simp [Fintype.sum_bool,two_mul]
    _ ≤ _ := by
      calc
        _ ≤ 2*(2*h+80*(ζ^3*h*(m:ℝ)^2+2*B^3/h^2)) := by gcongr
        _ = _ := by ring

#print axioms invSquare_telescoping
#print axioms invSquare_sum_range
#print axioms separated_charge_sum
end
end O35Formal

