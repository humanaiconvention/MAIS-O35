import VoteProb
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- The actual majority read count has an affinity exponent. The input r
is any worst legal comparison error, not a hidden actual response probability. -/
theorem voteProb_affinity (p r : ℝ) (hp : 0≤p ∧ p≤1) (hr : 0<r ∧ r≤1/2) (m : ℕ) :
    (p≤r → voteProb p m≤(2*Real.sqrt (r*(1-r)))^m) ∧
    (1-p≤r → 1-voteProb p m≤(2*Real.sqrt (r*(1-r)))^m) := by
  let A := Real.sqrt ((1-r)/r)
  let C := 2*Real.sqrt (r*(1-r))
  have hA2 : A^2=(1-r)/r := Real.sq_sqrt (by
    apply div_nonneg _ hr.1.le
    linarith [hr.2])
  have hA1 : 1≤A := by
    rw [←Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ hr.1).2
    linarith [hr.2]
  have hAp : 0<A := by linarith
  have hC : 0<C := by
    dsimp [C]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hr.1 (by linarith [hr.2])))
  have hCA : C*A=2*(1-r) := by
    dsimp [C,A]
    rw [mul_assoc,←Real.sqrt_mul (show 0≤r*(1-r) by nlinarith [hr.1,hr.2])]
    have he : r*(1-r)*((1-r)/r)=(1-r)^2 := by field_simp [ne_of_gt hr.1] <;> ring
    rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg (by linarith [hr.2] : 0≤1-r)]
  have hbase (e : ℝ) (he : 0≤e ∧ e≤r) : ((1-e)+e*A^2)/A≤C := by
    apply (div_le_iff₀ hAp).2
    rw [hCA]
    have h := mul_le_mul_of_nonneg_right he.2 (show 0≤A^2-1 by nlinarith)
    have hh : r*A^2=1-r := by rw [hA2]; field_simp [ne_of_gt hr.1]
    nlinarith
  constructor
  · intro h
    have hv := voteProb_upper_tilt p hp m A hA1
    exact hv.trans (pow_le_pow_left₀ (div_nonneg (add_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg hp.1 (sq_nonneg A))) hAp.le) (hbase p ⟨hp.1,h⟩) _)
  · intro h
    have hv := voteProb_lower_tilt p hp m A hA1
    have he := hbase (1-p) ⟨sub_nonneg.mpr hp.2,h⟩
    rw [sub_sub_cancel] at he
    exact hv.trans (pow_le_pow_left₀ (div_nonneg (add_nonneg hp.1 (mul_nonneg (sub_nonneg.mpr hp.2) (sq_nonneg A))) hAp.le) he _)

/-- Replace each query of an adaptive finite tree by m repeated samples of
the same public rational query and use its majority bit. -/
def voteCompile {Q Y : Type} (m : ℕ) : (n : ℕ) → FullTree Q Y n → FullTree Q Y (m*n)
  | 0,t => t
  | n+1,t => graftTree (m*n)
    (fun j => if m≤2*j then voteCompile m n t.2.2 else voteCompile m n t.2.1)
    m (countedReads t.1 id m 0)

theorem voteCompile_risk {Q Y : Type} (p : Q → ℝ) (l : Y → ℝ) (m : ℕ) :
    ∀ n (t : FullTree Q Y n),
      fullRisk p l (m*n) (voteCompile m n t)=fullRisk (fun q => voteProb (p q) m) l n t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    change fullRisk p l (m*n+m) _ = _
    rw [voteCompile,graftRisk,countedReads_risk]
    simp only [id,apply_ite,ih]
    let A := fullRisk (fun q => voteProb (p q) m) l n t.2.1
    let B := fullRisk (fun q => voteProb (p q) m) l n t.2.2
    change countRisk (p t.1) (fun j => if m≤2*j then B else A) m 0=
      (1-voteProb (p t.1) m)*A+voteProb (p t.1) m*B
    have he : (fun j : ℕ => if m≤2*j then B else A)=fun j => A+(B-A)*(if m≤2*j then 1 else 0) := by
      funext j
      split <;> rename_i h <;> simp [h] <;> ring
    rw [he,countRisk_affine]
    unfold voteProb
    ring

#print axioms voteProb_affinity
#print axioms voteCompile_risk
end
end O35Formal

