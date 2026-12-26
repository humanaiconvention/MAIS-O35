import NativeAnchor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Expect
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def fourthRoot (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)
theorem fourthRoot_nonneg (x : ℝ) : 0≤fourthRoot x := Real.sqrt_nonneg _
theorem fourthRoot_pow4 (x : ℝ) (hx : 0≤x) : fourthRoot x ^ 4=x := by
  unfold fourthRoot
  calc
    _ = (Real.sqrt (Real.sqrt x)^2)^2 := by ring
    _ = x := by rw [Real.sq_sqrt (Real.sqrt_nonneg x),Real.sq_sqrt hx]
theorem fourthRoot_mul (x y : ℝ) (hx : 0≤x) :
    fourthRoot (x*y)=fourthRoot x*fourthRoot y := by
  unfold fourthRoot
  rw [Real.sqrt_mul hx,Real.sqrt_mul (Real.sqrt_nonneg x)]

def adaptiveProb {Q Y : Type} (p : Q→ℝ) : (n : ℕ) → FullTree Q Y n → (Fin n→Bool) → ℝ
  | 0,_,_ => 1
  | n+1,t,b => bitMass (p t.1) (b 0) *
    adaptiveProb p n (if b 0 then t.2.2 else t.2.1) (Fin.tail b)
def adaptiveReport {Q Y : Type} : (n : ℕ) → FullTree Q Y n → (Fin n→Bool) → Y
  | 0,t,_ => t
  | n+1,t,b => adaptiveReport n (if b 0 then t.2.2 else t.2.1) (Fin.tail b)

theorem adaptiveProb_nonneg {Q Y : Type} (p : Q→ℝ) (hp : ∀ q,0≤p q ∧ p q≤1) :
    ∀ n (t : FullTree Q Y n) b,0≤adaptiveProb p n t b := by
  intro n
  induction n with
  | zero => intros; norm_num [adaptiveProb]
  | succ n ih =>
    intro t b
    unfold adaptiveProb
    apply mul_nonneg _ (ih _ _)
    cases h : b 0 <;> simp [bitMass,h,(hp t.1).1,(hp t.1).2]

theorem adaptiveRisk_sum {Q Y : Type} (p : Q→ℝ) (l : Y→ℝ) :
    ∀ n (t : FullTree Q Y n),
      fullRisk p l n t = ∑ b : Fin n→Bool,adaptiveProb p n t b*l (adaptiveReport n t b) := by
  intro n
  induction n with
  | zero => intro t; simp [fullRisk,adaptiveProb,adaptiveReport]
  | succ n ih =>
    intro t
    simp only [fullRisk,ih]
    let e : (Bool × (Fin n→Bool)) ≃ (Fin (n+1)→Bool) := Fin.consEquiv (fun _ => Bool)
    have hsum := e.sum_comp (fun b => adaptiveProb p (n+1) t b*l (adaptiveReport (n+1) t b))
    rw [← hsum,Fintype.sum_prod_type,Fintype.sum_bool]
    have he (b : Bool) (a : Fin n→Bool) : e (b,a)=Fin.cons b a := rfl
    simp_rw [he,adaptiveProb,adaptiveReport,Fin.cons_zero,Fin.tail_cons]
    simp only [bitMass,if_true,if_false,Bool.false_eq_true]
    rw [Finset.mul_sum,Finset.mul_sum]
    ring_nf

theorem adaptiveProb_sum {Q Y : Type} (p : Q→ℝ) :
    ∀ n (t : FullTree Q Y n),∑ b : Fin n→Bool,adaptiveProb p n t b=1 := by
  have h : ∀ n (t : FullTree Q Y n), fullRisk p (fun _ => 1) n t=1 := by
    intro n
    induction n with
    | zero => intro t; rfl
    | succ n ih => intro t; simp [fullRisk,ih]
  intro n t
  have hh := adaptiveRisk_sum p (fun _ => 1) n t
  simpa [h] using hh.symm

/-- The sum of transcript fourth roots grows by at least the one-read
moment. The bound permits adaptive query choices and idle fair bits. -/
theorem adaptiveFourthMoment {Q Y : Type} (p : Q→ℝ) (hp : ∀ q,0≤p q ∧ p q≤1)
    (s : ℝ) (hs : 0≤s) (hread : ∀ q,s≤fourthRoot (p q)+fourthRoot (1-p q)) :
    ∀ n (t : FullTree Q Y n),s^n≤∑ b : Fin n→Bool,fourthRoot (adaptiveProb p n t b) := by
  intro n
  induction n with
  | zero => intro t; simp [adaptiveProb,fourthRoot]
  | succ n ih =>
    intro t
    let e : (Bool × (Fin n→Bool)) ≃ (Fin (n+1)→Bool) := Fin.consEquiv (fun _ => Bool)
    have hsum := e.sum_comp (fun b => fourthRoot (adaptiveProb p (n+1) t b))
    rw [← hsum,Fintype.sum_prod_type,Fintype.sum_bool]
    have he (b : Bool) (a : Fin n→Bool) : e (b,a)=Fin.cons b a := rfl
    simp_rw [he,adaptiveProb,Fin.cons_zero,Fin.tail_cons]
    simp only [bitMass,if_true,if_false,Bool.false_eq_true]
    simp_rw [fourthRoot_mul _ _ ((hp t.1).1),fourthRoot_mul _ _ (sub_nonneg.mpr (hp t.1).2),← Finset.mul_sum]
    have h0 := mul_le_mul_of_nonneg_left (ih t.2.1) (fourthRoot_nonneg (1-p t.1))
    have h1 := mul_le_mul_of_nonneg_left (ih t.2.2) (fourthRoot_nonneg (p t.1))
    calc
      s^(n+1) = s*s^n := by rw [pow_succ]; ring
      _ ≤ (fourthRoot (p t.1)+fourthRoot (1-p t.1))*s^n :=
        mul_le_mul_of_nonneg_right (hread t.1) (pow_nonneg hs _)
      _ ≤ _ := by nlinarith

#print axioms fourthRoot_pow4
#print axioms fourthRoot_mul
#print axioms adaptiveProb_nonneg
#print axioms adaptiveRisk_sum
#print axioms adaptiveProb_sum
#print axioms adaptiveFourthMoment
end
end O35Formal
open Set Finset
namespace O35Formal
noncomputable section

def rootGrid {M : ℕ} (i : Fin M) : ℝ := (i.val:ℝ)/(M:ℝ)
def smoothDist {M : ℕ} (y : ℝ) (i : Fin M) : ℝ := |rootGrid i-y|+1/(M:ℝ)

theorem smoothDist_pos {M : ℕ} (hM : 0<M) (y : ℝ) (i : Fin M) : 0<smoothDist y i := by
  unfold smoothDist
  exact add_pos_of_nonneg_of_pos (abs_nonneg _) (one_div_pos.mpr (by exact_mod_cast hM))

theorem inverseSqrt_telescoping (k : ℕ) :
    1/Real.sqrt ((k:ℝ)+1) ≤ 2*(Real.sqrt ((k:ℝ)+1)-Real.sqrt k) := by
  have h0 : 0≤(k:ℝ) := by positivity
  have h1 : 0<Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have h2 := Real.sqrt_le_sqrt (show (k:ℝ)≤(k:ℝ)+1 by linarith)
  apply (div_le_iff₀ h1).2
  nlinarith [Real.sq_sqrt h0,Real.sq_sqrt (show 0≤(k:ℝ)+1 by positivity),
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h2)]

theorem inverseSqrt_sum_range (M : ℕ) :
    (∑ k ∈ range M,1/Real.sqrt ((k:ℝ)+1))≤2*Real.sqrt (M:ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h := inverseSqrt_telescoping k
    push_cast
    linarith

def natGap (i j : ℕ) := if i≤j then j-i else i-j

theorem natGap_bdd (M j : ℕ) (hj : j≤M) (i : Fin M) : natGap i.val j≤M := by
  unfold natGap
  split <;> omega

theorem natGap_code_injective (M j : ℕ) (hj : j≤M) :
    Function.Injective (fun i : Fin M => (decide (i.val≤j), (⟨natGap i.val j,by
      have h:=natGap_bdd M j hj i; omega⟩ : Fin (M+1)))) := by
  intro i i' he
  have hbool := congrArg Prod.fst he
  have hgap := congrArg (fun x : Bool × Fin (M+1) => x.2.val) he
  change natGap i.val j=natGap i'.val j at hgap
  apply Fin.ext
  by_cases h : i.val≤j
  · have h' : i'.val≤j := by simpa [h] using hbool.symm
    simp [natGap,h,h'] at hgap
    omega
  · have h' : ¬ i'.val≤j := by simpa [h] using hbool.symm
    simp [natGap,h,h'] at hgap
    omega

theorem smoothDist_gap {M : ℕ} (hM : 0<M) (y : ℝ) (hy : 0≤y ∧ y≤1)
    (i : Fin M) :
    max 1 ((natGap i.val ⌊(M:ℝ)*y⌋₊ : ℕ):ℝ) ≤ (M:ℝ)*smoothDist y i := by
  let j := ⌊(M:ℝ)*y⌋₊
  have hMp : 0<(M:ℝ) := by exact_mod_cast hM
  have hMn : (M:ℝ)≠0 := ne_of_gt hMp
  have hjl : (j:ℝ)≤(M:ℝ)*y := Nat.floor_le (mul_nonneg hMp.le hy.1)
  have hju : (M:ℝ)*y<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have hEq : (M:ℝ)*smoothDist y i=|(i.val:ℝ)-(M:ℝ)*y|+1 := by
    unfold smoothDist rootGrid
    rw [mul_add]
    have hab : (M:ℝ)*|(i.val:ℝ)/(M:ℝ)-y| = |(M:ℝ)*((i.val:ℝ)/(M:ℝ)-y)| := by rw [abs_mul,abs_of_nonneg hMp.le]
    have he : (M:ℝ)*((i.val:ℝ)/(M:ℝ)-y)=(i.val:ℝ)-(M:ℝ)*y := by
      rw [mul_sub]; field_simp
    rw [hab,he]; field_simp
  rw [hEq]
  apply max_le
  · linarith [abs_nonneg ((i.val:ℝ)-(M:ℝ)*y)]
  · change ((natGap i.val j:ℕ):ℝ)≤_
    unfold natGap
    split
    · rename_i hi
      rw [Nat.cast_sub hi]
      linarith [(abs_le.mp (le_refl |(i.val:ℝ)-(M:ℝ)*y|)).1]
    · rename_i hi
      rw [Nat.cast_sub (le_of_lt (Nat.lt_of_not_ge hi))]
      linarith [(abs_le.mp (le_refl |(i.val:ℝ)-(M:ℝ)*y|)).2]

theorem smoothDist_inverse_bound {M : ℕ} (hM : 0<M) (y : ℝ) (hy : 0≤y ∧ y≤1)
    (i : Fin M) :
    1/Real.sqrt (smoothDist y i) ≤ Real.sqrt (M:ℝ)/
      Real.sqrt (max 1 ((natGap i.val ⌊(M:ℝ)*y⌋₊:ℕ):ℝ)) := by
  have hd := smoothDist_pos hM y i
  have hMp : 0<(M:ℝ) := by exact_mod_cast hM
  have hg := smoothDist_gap hM y hy i
  have h := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_mul hMp.le] at h
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr (lt_of_lt_of_le
    (by norm_num : (0:ℝ)<1) (le_max_left _ _)))).2
  simpa [mul_comm] using h

theorem smoothDist_inverse_sum {M : ℕ} (hM : 0<M) (y : ℝ) (hy : 0≤y ∧ y≤1) :
    (∑ i : Fin M,1/Real.sqrt (smoothDist y i))≤6*(M:ℝ) := by
  classical
  let j := ⌊(M:ℝ)*y⌋₊
  have hj : j≤M := by
    have h := Nat.floor_le_floor (show (M:ℝ)*y≤(M:ℝ) by nlinarith [hy.2,Nat.cast_nonneg (α:=ℝ) M])
    simpa [j] using h
  let e := fun i : Fin M => (decide (i.val≤j), (⟨natGap i.val j,by have h:=natGap_bdd M j hj i; omega⟩ : Fin (M+1)))
  let f := fun z : Bool × Fin (M+1) => 1/Real.sqrt (max 1 (z.2.val:ℝ))
  have hf : ∀ z,0≤f z := fun z => by dsimp [f]; positivity
  have he : Function.Injective e := natGap_code_injective M j hj
  have hSum : (∑ k : Fin (M+1),1/Real.sqrt (max 1 (k.val:ℝ))) ≤ 1+2*Real.sqrt M := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,Nat.cast_zero,Nat.cast_add,Nat.cast_one,max_eq_left (by norm_num : (0:ℝ)≤1),Real.sqrt_one,div_one]
    have hmax (k : Fin M) : max 1 ((k.val:ℝ)+1)=(k.val:ℝ)+1 := max_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) k.val])
    simp_rw [hmax]
    have hh := inverseSqrt_sum_range M
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => 1/Real.sqrt ((k:ℝ)+1))] at hh
    linarith
  have hM' : 0≤(M:ℝ) := by positivity
  have hS : 1≤Real.sqrt (M:ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hM)
  calc
    _ ≤ ∑ i : Fin M,Real.sqrt (M:ℝ)*f (e i) := Finset.sum_le_sum (fun i _ => by
      have h:=smoothDist_inverse_bound hM y hy i
      simpa [e,f,j,div_eq_mul_inv] using h)
    _ = Real.sqrt (M:ℝ)*(∑ i : Fin M,f (e i)) := by rw [Finset.mul_sum]
    _ ≤ Real.sqrt (M:ℝ)*(∑ z : Bool × Fin (M+1),f z) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [← Finset.sum_image he.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => hf z)
    _ = Real.sqrt (M:ℝ)*(2*∑ k : Fin (M+1),1/Real.sqrt (max 1 (k.val:ℝ))) := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      unfold f
      ring
    _ ≤ Real.sqrt (M:ℝ)*(2*(1+2*Real.sqrt (M:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum (by norm_num)) (Real.sqrt_nonneg _)
    _ ≤ 6*(M:ℝ) := by
      nlinarith [Real.sq_sqrt hM',mul_nonneg (sub_nonneg.mpr hS) (Real.sqrt_nonneg (M:ℝ))]

#print axioms smoothDist_pos
#print axioms inverseSqrt_telescoping
#print axioms inverseSqrt_sum_range
#print axioms natGap_code_injective
#print axioms smoothDist_gap
#print axioms smoothDist_inverse_bound
#print axioms smoothDist_inverse_sum
end
end O35Formal
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem fourth_power_sum_le {I : Type*} [Fintype I] (f : I→ℝ) :
    (∑ i,f i)^4 ≤ (Fintype.card I:ℝ)^3*(∑ i,f i^4) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) f (fun _ => (1:ℝ))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => (f i)^2) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h1 h2
  have hsq : 0 ≤ ∑ i,f i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hcard : 0≤(Fintype.card I:ℝ) := by positivity
  calc
    _ = ((∑ i,f i)^2)^2 := by ring
    _ ≤ ((∑ i,f i^2)*(Fintype.card I:ℝ))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (Fintype.card I:ℝ)^2*(∑ i,f i^2)^2 := by ring
    _ ≤ (Fintype.card I:ℝ)^2*((∑ i,(f i^2)^2)*(Fintype.card I:ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by simp_rw [← pow_mul]; ring

theorem smoothDist_fourth_holder {M : ℕ} (hM : 0<M) (y : ℝ) (hy : 0≤y ∧ y≤1)
    (L : Fin M→ℝ) (hL : ∀ i,0≤L i) :
    (∑ i,fourthRoot (L i))^4≤36*(M:ℝ)^3*(∑ i,L i*smoothDist y i) := by
  let d := smoothDist (M:=M) y
  have hd : ∀ i,0<d i := smoothDist_pos hM y
  have hD : ∀ i,0≤L i*d i := fun i => mul_nonneg (hL i) (hd i).le
  have hroot : ∀ i,0<fourthRoot (d i) := fun i => Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hd i))
  have hmul (i : Fin M) : fourthRoot (L i*d i)*(1/fourthRoot (d i))=fourthRoot (L i) := by
    rw [fourthRoot_mul _ _ (hL i)]; field_simp [ne_of_gt (hroot i)]
  have hsq (i : Fin M) : fourthRoot (L i*d i)^2=Real.sqrt (L i*d i) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hInv (i : Fin M) : (1/fourthRoot (d i))^2=1/Real.sqrt (d i) := by
    rw [div_pow,one_pow,show fourthRoot (d i)^2=Real.sqrt (d i) from Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin M))
    (fun i => fourthRoot (L i*d i)) (fun i => 1/fourthRoot (d i))
  simp_rw [hmul,hsq,hInv] at h1
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin M))
    (fun i => Real.sqrt (L i*d i)) (fun _ => (1:ℝ))
  have hsq2 (i : Fin M) : Real.sqrt (L i*d i)^2=L i*d i := Real.sq_sqrt (hD i)
  simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin,hsq2] at h2
  have h2' := h2
  have hInvSum : (∑ i,1/Real.sqrt (d i))≤6*(M:ℝ) := smoothDist_inverse_sum hM y hy
  have hInvNonneg : 0≤∑ i,1/Real.sqrt (d i) := Finset.sum_nonneg (fun i _ => by positivity)
  have hsumD : 0≤∑ i,L i*d i := Finset.sum_nonneg (fun i _ => hD i)
  have hn : 0≤(M:ℝ) := by positivity
  calc
    _ = ((∑ i,fourthRoot (L i))^2)^2 := by ring
    _ ≤ ((∑ i,Real.sqrt (L i*d i))*(∑ i,1/Real.sqrt (d i)))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i,Real.sqrt (L i*d i))^2*(∑ i,1/Real.sqrt (d i))^2 := mul_pow .. 
    _ ≤ ((∑ i,L i*d i)*(M:ℝ))*(6*(M:ℝ))^2 :=
      mul_le_mul h2' (pow_le_pow_left₀ hInvNonneg hInvSum 2) (sq_nonneg _) (mul_nonneg hsumD hn)
    _ = _ := by unfold d; ring

theorem adaptive_scalar_grid_lower {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (n M : ℕ) (hM : 0<M) (w : Fin M→World lam δ ζ u K) (s D : ℝ)
    (hs : 0≤s) (hD : 0<D) (hz : 0≤ζ ∧ ζ<1/2)
    (hread : ∀ i q,s≤fourthRoot (nativeLabelMean (w i) q)+fourthRoot (1-nativeLabelMean (w i) q))
    (y : NativeReportSpace→ℝ) (hy : ∀ v,0≤y v ∧ y v≤1)
    (hloss : ∀ i v,D*|rootGrid i-y v|≤nativeReportLoss (w i).truth v)
    (t : NativePurePolicy n) :
    D*((M:ℝ)*(s^4/8)^n/36-1)≤∑ i,nativeFullRisk (w i) n t := by
  let P := fun (i : Fin M) (b : Fin n→Bool) => adaptiveProb (nativeLabelMean (w i)) n t b
  let Y := fun b : Fin n→Bool => y (adaptiveReport n t b)
  let dist := fun (b : Fin n→Bool) (i : Fin M) => smoothDist (Y b) i
  let A := fun b : Fin n→Bool => ∑ i,fourthRoot (P i b)
  let T := ∑ b : Fin n→Bool,∑ i,P i b*dist b i
  have hP : ∀ i b,0≤P i b := fun i b => adaptiveProb_nonneg _ (nativeLabelMean_bounds (w i) hz) n t b
  have hA : ∀ b, (A b)^4 ≤ 36*(M:ℝ)^3*(∑ i,P i b*dist b i) :=
    fun b => smoothDist_fourth_holder hM (Y b) (hy _) (fun i => P i b) (fun i => hP i b)
  have hSum : (M:ℝ)*s^n ≤ ∑ b,A b := by
    unfold A
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : Fin M,s^n := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => adaptiveFourthMoment _ (nativeLabelMean_bounds (w i) hz) s hs (hread i) n t)
  have hCard : (Fintype.card (Fin n→Bool):ℝ)=(2:ℝ)^n := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    push_cast; rfl
  have hAgg : ((M:ℝ)*s^n)^4≤((2:ℝ)^n)^3*(36*(M:ℝ)^3*T) := by
    calc
      _ ≤ (∑ b,A b)^4 := pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg hs _)) hSum 4
      _ ≤ (Fintype.card (Fin n→Bool):ℝ)^3*(∑ b,A b^4) := fourth_power_sum_le A
      _ ≤ _ := by
        rw [hCard]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ ∑ b,36*(M:ℝ)^3*(∑ i,P i b*dist b i) := Finset.sum_le_sum (fun b _ => hA b)
          _ = _ := by rw [Finset.mul_sum]
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hPow : (0:ℝ)<(8:ℝ)^n := by positivity
  have hT : (M:ℝ)*(s^4/8)^n/36≤T := by
    have hag : (M:ℝ)^4*(s^4)^n ≤ (8:ℝ)^n*(36*(M:ℝ)^3*T) := by
      have he₁ : (s^n)^4=(s^4)^n := by rw [← pow_mul, Nat.mul_comm n 4,pow_mul]
      have he₂ : ((2:ℝ)^n)^3=(8:ℝ)^n := by rw [← pow_mul,Nat.mul_comm n 3,pow_mul]; norm_num
      rw [mul_pow,he₁,he₂] at hAgg
      exact hAgg
    have h' : (M:ℝ)*(s^4)^n ≤ (8:ℝ)^n*36*T := by
      apply (le_of_mul_le_mul_left ?_ (show 0<(M:ℝ)^3 by positivity))
      nlinarith [hag]
    rw [div_pow]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<36)).2
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hPow).2 (by nlinarith)
  have hrisk : ∀ i, D*((∑ b,P i b*dist b i)-1/(M:ℝ))≤nativeFullRisk (w i) n t := by
    intro i
    unfold nativeFullRisk
    rw [adaptiveRisk_sum]
    have heq : (∑ b,P i b*dist b i)-1/(M:ℝ)=∑ b,P i b*|rootGrid i-Y b| := by
      unfold dist smoothDist
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,adaptiveProb_sum]
      ring
    rw [heq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    have h := mul_le_mul_of_nonneg_left (hloss i (adaptiveReport n t b)) (hP i b)
    dsimp [P,Y] at *
    nlinarith
  have hh : D*(T-1)≤∑ i,nativeFullRisk (w i) n t := by
    calc
      _ = ∑ i,D*((∑ b,P i b*dist b i)-1/(M:ℝ)) := by
        unfold T
        rw [Finset.sum_comm]
        simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hrisk i)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hT _) hD.le).trans hh

#print axioms fourth_power_sum_le
#print axioms smoothDist_fourth_holder
#print axioms adaptive_scalar_grid_lower
end
end O35Formal
