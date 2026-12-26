import NativeCover
import DirectOuter
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section
set_option maxHeartbeats 1000000

theorem logTwo_lower : (1/2:ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [show (1/2:ℝ)=2⁻¹ by norm_num,Real.log_inv] at h
  linarith

theorem rank_depth_budget (P : ℕ) :
    ∃ n : ℕ, P ≤ 2^n ∧ (n:ℝ) ≤ 1+2*Real.log ((P:ℝ)+1) := by
  let X := Real.log ((P:ℝ)+1)
  have hX : 0 ≤ X := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) P])
  let n := ⌈X/Real.log 2⌉₊
  have h2 : 0 < Real.log 2 := by linarith [logTwo_lower]
  have h1 : X/Real.log 2 ≤ (n:ℝ) := Nat.le_ceil _
  have h3 : (n:ℝ) ≤ X/Real.log 2+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hh := (div_le_iff₀ h2).1 h1
  have hp : (P:ℝ)+1 ≤ (2:ℝ)^n := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_pow]
    exact hh
  have hq : (P:ℝ) ≤ (2:ℝ)^n := by linarith
  refine ⟨n,by exact_mod_cast hq,?_⟩
  have he : X/Real.log 2 ≤ 2*X := (div_le_iff₀ h2).2 (by nlinarith [mul_nonneg hX (show 0 ≤ Real.log 2-1/2 by linarith [logTwo_lower])])
  linarith

def outerEffectiveNoise (lam δ ζ h : ℝ) : ℝ :=
  ζ+(1-2*ζ)*(12*δ*ζ/((lam/(1+lam))*h))

def outerReadBound (lam δ ζ h : ℝ) (P : ℕ) : ℝ :=
  if ζ ≤ h/2 then 80*(1+2*Real.log ((P:ℝ)+1)) else
    let C := -Real.log (2*Real.sqrt (outerEffectiveNoise lam δ ζ h*(1-outerEffectiveNoise lam δ ζ h)))
    48*(5*(1+2*Real.log ((P:ℝ)+1))+2*(60/C+1)*(8*Real.log (2*(P:ℝ)+1)+1)+320*(-Real.log h)/C)

theorem fine_error_budget (lam δ ζ h : ℝ) (a : ℕ) (hlam : 0 < lam)
    (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2) (hh : 0 < h)
    (hreg : δ ≤ (lam/(1+lam))*h/48) (ha : ζ*(a:ℝ) ≤ 1+ζ) :
    5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/(lam/(1+lam)))^3/h^2 ≤ 326*h := by
  let a0 := lam/(1+lam)
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have hb : 0 ≤ ζ*(a:ℝ) := mul_nonneg hz.1 (by positivity)
  have hsq := pow_le_pow_left₀ hb (ha.trans (show 1+ζ ≤ 3/2 by linarith [hz.2])) 2
  have hsq' := mul_le_mul_of_nonneg_left hsq hz.1
  have hnoise : ζ^3*(a:ℝ)^2 ≤ 2 := by
    calc
      _ = ζ*(ζ*(a:ℝ))^2 := by ring
      _  ≤  ζ*(3/2)^2 := hsq'
      _  ≤  2 := by linarith [hz.2]
  have hN := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnoise (by norm_num : (0:ℝ) ≤ 160)) hh.le
  have hgap : 2*δ/a0 ≤ h/8 := by
    apply (div_le_iff₀ ha0).2
    change δ ≤ a0*h/48 at hreg
    nlinarith [mul_nonneg ha0.le hh.le]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2*δ/a0) hgap 3
  have hD : 320*(2*δ/a0)^3/h^2 ≤ h := by
    apply (div_le_iff₀ (by positivity : 0 < h^2)).2
    have hpos : 0 ≤ h^3 := by positivity
    nlinarith [hp]
  change _+320*(2*δ/a0)^3/h^2 ≤ _
  nlinarith [hN,hD]

/-- Full native explicit outer policy for arbitrary original public compact
loci satisfying O34. All shifted-grid covers are constructed from K;
there is no longer a cover or packing hypothesis beyond the original model.
The mesh h is public; the native expected graph/MAX loss is bounded at
explicit deterministic read cap. -/
theorem native_outer_mesh_recovery (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (L δ0 h : ℝ) (hlam : 0 < lam) (hu : utilityAdmissible lam u)
    (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2) (hL : 0 ≤ L) (hδ0 : 0 < δ0)
    (hO34 : O34Local lam u K L δ0) (hn : ∃ model∈K,admissible lam model)
    (hh : 0 < h ∧ h ≤ 1) (hreg : δ ≤ (lam/(1+lam))*h/48)
    (e : Fin 16 ≃ (Fin 4 × Fin 4)) :
    ∃ N : ℕ, (N:ℝ) ≤ outerReadBound lam δ ζ h (nativePackingSize lam K (h/4)) ∧
      ∃ t : NativePurePolicy N,∀ w : World lam δ ζ u K,
        nativeFullRisk w N t ≤ 22000*(max (L/4) (1/(4*δ0))+1)*h := by
  classical
  let P := nativePackingSize lam K (h/4)
  let Cinv := max (L/4) (1/(4*δ0))
  have hCinv : 0 ≤ Cinv := le_trans (by positivity : 0 ≤ L/4) (le_max_left _ _)
  let a0 := lam/(1+lam)
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have hP : 0 < P := nativePackingSize_pos lam K (h/4) hlam.le (by linarith [hh.1]) hn
  obtain ⟨n,hpow,hncap⟩ := rank_depth_budget P
  have hh4 : 0 < h ∧ h ≤ 4 := ⟨hh.1,by linarith [hh.2]⟩
  by_cases hsmall : ζ ≤ h/2
  · let a := ⌈2/h⌉₊
    have ha1 : 2/h ≤ (a:ℝ) := Nat.le_ceil _
    have ha2 : (a:ℝ) ≤ 2/h+1 := (Nat.ceil_lt_add_one (show 0≤2/h by exact div_nonneg (by norm_num) hh.1.le)).le
    have ha : 2 ≤ h*(a:ℝ) := by have h' := (div_le_iff₀ hh.1).1 ha1; linarith
    have haz : ζ*(a:ℝ) ≤ 1+ζ := by
      have h1 := mul_le_mul_of_nonneg_left ha2 hz.1
      have h2 : ζ*(2/h) ≤ 1 := by
        rw [←mul_div_assoc]
        apply (div_le_iff₀ hh.1).2
        linarith [hsmall]
      nlinarith [h1,h2]
    have hdata := fun j : Fin 16 => native_global_cover_exists lam u K (pureQuery (e j).1 (e j).2) hlam.le hu h hh4 n a hpow ha
    choose M c hM hc hcb hspace hcover hrange using hdata
    have hcov (model : Model) (hm : model∈K) (ha : admissible lam model) (j : Fin 16) :
        ∃ i < M j, |score (gap u) model (e j).1 (e j).2-c j i| ≤ h := by
      simpa only [queryScore_pure] using hcover j model hm ha
    have hra (model : Model) (hm : model∈K) (ha : admissible lam model) (j : Fin 16) (i : ℕ) (hi : i < M j) :
        |score (gap u) model (e j).1 (e j).2-c j i| ≤ h*(a:ℝ) := by
      simpa only [queryScore_pure] using hrange j model hm ha i hi
    obtain ⟨t,ht⟩ := native_direct_outer_from_cover lam δ ζ u K L δ0 h h hlam hu hδ hz hL hδ0 hh.1 hh.1
      hO34 hn e n a M c hM hc hcb (fun j i k hi hk hne => hspace j i hi k hk hne) hcov hra
    refine ⟨(5*n)*16,?_,t,?_⟩
    · unfold outerReadBound
      rw [if_pos hsmall]
      push_cast
      change _ ≤ 80*(1+2*Real.log ((P:ℝ)+1))
      linarith
    · intro w
      have hR := fine_error_budget lam δ ζ h a hlam hδ hz hh.1 hreg haz
      have hw := ht w
      change nativeFullRisk w ((5*n)*16) t ≤ Cinv*(32*(5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/a0)^3/h^2)+h) at hw
      have hb := mul_le_mul_of_nonneg_left (show 32*(5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/a0)^3/h^2)+h ≤ 22000*h by
        change 5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/a0)^3/h^2 ≤ 326*h at hR
        linarith) hCinv
      have he : Cinv*(22000*h) ≤ 22000*(Cinv+1)*h := by nlinarith [hh.1]
      exact hw.trans (hb.trans he)
  · have hζp : 0 < ζ := by linarith [hh.1]
    let width := h/ζ
    let g := width/6
    have hwidth : 0 < width := div_pos hh.1 hζp
    have hw1 : h ≤ width := (le_div_iff₀ hζp).2 (by nlinarith [hh.1,hz.2])
    have hw2 : width ≤ 2 := (div_le_iff₀ hζp).2 (by linarith)
    have hg : 0 < g ∧ g ≤ 2 := ⟨by dsimp [g]; positivity,by dsimp [g]; linarith⟩
    let a := ⌈1/ζ⌉₊
    have ha1 : 1/ζ ≤ (a:ℝ) := Nat.le_ceil _
    have ha2 : (a:ℝ) ≤ 1/ζ+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have ha : width ≤ h*(a:ℝ) := by
      have h := mul_le_mul_of_nonneg_left ha1 hh.1.le
      simpa [width,div_eq_mul_inv,mul_assoc] using h
    have haz : ζ*(a:ℝ) ≤ 1+ζ := by
      have h1 := mul_le_mul_of_nonneg_left ha2 hz.1
      have he : ζ*(1/ζ+1)=1+ζ := by field_simp
      rwa [he] at h1
    let r := outerEffectiveNoise lam δ ζ h
    let v := 12*δ*ζ/(a0*h)
    have hvel : 0 ≤ v ∧ v ≤ ζ/4 := by
      constructor
      · dsimp [v]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ) hz.1) (mul_nonneg ha0.le hh.1.le)
      · dsimp [v]
        apply (div_le_iff₀ (mul_pos ha0 hh.1)).2
        change δ ≤ a0*h/48 at hreg
        have hv := mul_le_mul_of_nonneg_right hreg hz.1
        nlinarith
    have hrEq : r=ζ+(1-2*ζ)*v := rfl
    have hr : 0 < r ∧ r < 1/2 := by
      rw [hrEq]
      constructor
      · nlinarith [mul_nonneg (show 0 ≤ 1-2*ζ by linarith [hz.2]) hvel.1]
      · have hgap : 0 < (1-2*ζ)*(1-2*v) := mul_pos (by linarith [hz.2]) (by linarith [hvel.2,hz.2])
        nlinarith
    have hrbound : ζ+(1-2*ζ)*(δ/((lam/(1+lam))*g/2)) ≤ r := by
      have he : δ/(a0*g/2)=v := by dsimp [v,g,width]; field_simp [ne_of_gt hζp,ne_of_gt ha0,ne_of_gt hh.1] <;> ring
      change ζ+(1-2*ζ)*(δ/(a0*g/2)) ≤ r
      rw [he,hrEq]
    have hdata (j : Fin 16) : Nonempty (PublicScoreCover lam u K (pureQuery (e j).1 (e j).2) h g n a (2*P)) :=
      native_public_cover_exists lam u K _ hlam.le hu hn h width hh4 hw1 n a hpow ha
    let cover := fun j => Classical.choice (hdata j)
    obtain ⟨N,hN,t,ht⟩ := native_outer_from_public_covers lam δ ζ u K L δ0 h h g r h hlam hu hδ hz hL hδ0 hh.1
      hO34 hn hh.1 hg hr hrbound hh n a (2*P) (by omega) e cover
    refine ⟨N,?_,t,?_⟩
    · unfold outerReadBound
      rw [if_neg hsmall]
      let C := -Real.log (2*Real.sqrt (r*(1-r)))
      change (N:ℝ) ≤ 48*(5*(1+2*Real.log ((P:ℝ)+1))+2*(60/C+1)*(8*Real.log (2*(P:ℝ)+1)+1)+320*(-Real.log h)/C)
      push_cast at hN
      change (N:ℝ) ≤ 48*(5*(n:ℝ)+2*(60/C+1)*(8*Real.log (2*(P:ℝ)+1)+1)+320*(-Real.log h)/C) at hN
      linarith
    · intro w
      have hR := fine_error_budget lam δ ζ h a hlam hδ hz hh.1 hreg haz
      have hw := ht w
      change nativeFullRisk w N t ≤ Cinv*(64*(5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/a0)^3/h^2+2*h)+h) at hw
      have hb := mul_le_mul_of_nonneg_left (show 64*(5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/a0)^3/h^2+2*h)+h ≤ 22000*h by
        change 5*h+160*ζ^3*h*(a:ℝ)^2+320*(2*δ/a0)^3/h^2 ≤ 326*h at hR
        linarith) hCinv
      have he : Cinv*(22000*h) ≤ 22000*(Cinv+1)*h := by nlinarith [hh.1]
      exact hw.trans (hb.trans he)

#print axioms rank_depth_budget
#print axioms native_outer_mesh_recovery
end
end O35Formal

