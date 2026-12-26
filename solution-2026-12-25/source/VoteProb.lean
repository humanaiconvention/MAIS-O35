import MajorityCompile
import BlockDrift
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Exactly m repeated bits using one label; this real recursion evaluates
every branch of the binomial experiment. -/
def countRisk (p : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,k => f k
  | m+1,k => (1-p)*countRisk p f m k+p*countRisk p f m (k+1)

theorem countedReads_risk {Q Y : Type} (p : Q → ℝ) (q : Q) (f : ℕ → Y) (l : Y → ℝ) :
    ∀ m k, fullRisk p l m (countedReads q f m k)=countRisk (p q) (fun j => l (f j)) m k := by
  intro m
  induction m with
  | zero => intro k; rfl
  | succ m ih => intro k; simp only [countedReads,fullRisk,countRisk,ih]

theorem countRisk_const (p v : ℝ) : ∀ m k, countRisk p (fun _ => v) m k=v := by
  intro m
  induction m with
  | zero => intro k; rfl
  | succ m ih => intro k; simp only [countRisk,ih]; ring

theorem countRisk_affine (p A B : ℝ) (f : ℕ → ℝ) :
    ∀ m k, countRisk p (fun j => A+B*f j) m k=A+B*countRisk p f m k := by
  intro m
  induction m with
  | zero => intro k; rfl
  | succ m ih => intro k; simp only [countRisk,ih]; ring

theorem countRisk_mono_interval (p : ℝ) (hp : 0  ≤  p ∧ p  ≤  1) (f g : ℕ → ℝ) :
    ∀ m k, (∀ j, k  ≤  j → j  ≤  k+m → f j  ≤  g j) → countRisk p f m k  ≤  countRisk p g m k := by
  intro m
  induction m with
  | zero => intro k h; exact h k le_rfl (by omega)
  | succ m ih =>
    intro k h
    simp only [countRisk]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih k (fun j hj1 hj2 => h j hj1 (by omega))) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (ih (k+1) (fun j hj1 hj2 => h j (by omega) (by omega))) hp.1)

theorem countRisk_pow (p A : ℝ) :
    ∀ m k, countRisk p (fun j => A^j) m k = A^k*((1-p)+p*A)^m := by
  intro m
  induction m with
  | zero => intro k; simp [countRisk]
  | succ m ih =>
    intro k
    simp only [countRisk,ih,pow_succ]
    ring

/-- Majority of m bits; a tie is deterministically labelled one. For an odd
block the majority complement is exact. The theorem below treats both
directions of error directly rather than relying on tie symmetry. -/
def voteProb (p : ℝ) (m : ℕ) : ℝ :=
  countRisk p (fun j => if m ≤ 2*j then 1 else 0) m 0

theorem voteProb_bounds (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ) :
    0 ≤ voteProb p m ∧ voteProb p m ≤ 1 := by
  unfold voteProb
  constructor
  · have h := countRisk_mono_interval p hp (fun _ => (0:ℝ)) (fun j => if m≤2*j then 1 else 0) m 0 (by
      intro j _ _; split <;> norm_num)
    simpa only [countRisk_const] using h
  · have h := countRisk_mono_interval p hp (fun j => if m≤2*j then (1:ℝ) else 0) (fun _ => 1) m 0 (by
      intro j _ _; split <;> norm_num)
    simpa only [countRisk_const] using h

/-- Wrong-majority tail (true bit zero) with any chosen exponential tilt. -/
theorem voteProb_upper_tilt (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ)
    (A : ℝ) (hA : 1 ≤ A) :
    voteProb p m ≤ (((1-p)+p*A^2)/A)^m := by
  have hAp : 0 < A := by linarith
  have h := countRisk_mono_interval p hp
    (fun j => if m ≤ 2*j then (1:ℝ) else 0) (fun j => (A^2)^j/A^m) m 0 (by
      intro j _ _
      split
      · rename_i hj
        apply (le_div_iff₀ (pow_pos hAp m)).2
        rw [one_mul,←pow_mul]
        exact pow_le_pow_right₀ hA hj
      · positivity)
  have heq : (fun j : ℕ => (A^2)^j/A^m)=fun j => 0+(1/A^m)*(A^2)^j := by
    funext j; ring
  rw [heq,countRisk_affine,countRisk_pow,pow_zero,one_mul,zero_add] at h
  unfold voteProb
  rw [div_pow]
  simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using h

/-- A windowed reflection identity for a count with zero initial offset. -/
theorem countRisk_flip {f : ℕ → ℝ} (p : ℝ) :
    ∀ m k l, countRisk p f m k =
      countRisk (1-p) (fun j => f (k+m+l-j)) m l := by
  intro m
  induction m with
  | zero =>
    intro k l
    simp [countRisk,show k+0+l-l=k by omega]
  | succ m ih =>
    intro k l
    simp only [countRisk]
    rw [ih k (l+1),ih (k+1) l]
    have he1 : (fun j : ℕ => f (k+m+(l+1)-j))=fun j => f (k+(m+1)+l-j) := by
      funext j; congr 1; omega
    have he2 : (fun j : ℕ => f ((k+1)+m+l-j))=fun j => f (k+(m+1)+l-j) := by
      funext j; congr 1; omega
    rw [he1,he2]
    ring

theorem voteProb_lower_tilt (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ)
    (A : ℝ) (hA : 1 ≤ A) :
    1-voteProb p m ≤ ((p+(1-p)*A^2)/A)^m := by
  have hAp : 0 < A := by linarith
  have heq : 1-voteProb p m=countRisk p (fun j => 1-(if m ≤ 2*j then 1 else 0)) m 0 := by
    unfold voteProb
    simp_rw [sub_eq_add_neg]
    have he : (fun j : ℕ => 1+ -(if m ≤ 2*j then (1:ℝ) else 0))=fun j => 1+(-1)*(if m ≤ 2*j then (1:ℝ) else 0) := by funext j; ring
    rw [he,countRisk_affine]; ring
  rw [heq,countRisk_flip p m 0 0]
  have hh : ∀ j, 0 ≤ j → j ≤ 0+m → 1-(if m ≤ 2*(0+m+0-j) then (1:ℝ) else 0) ≤ (A^2)^j/A^m := by
    intro j _ hj
    split
    · simp; positivity
    · rename_i h
      have hlt : m ≤ 2*j := by omega
      simp only [sub_zero]
      apply (le_div_iff₀ (pow_pos hAp m)).2
      rw [one_mul,←pow_mul]
      exact pow_le_pow_right₀ hA hlt
  have h := countRisk_mono_interval (1-p) ⟨by linarith [hp.2],by linarith [hp.1]⟩ _ _ m 0 hh
  have he : (fun j : ℕ => (A^2)^j/A^m)=fun j => 0+(1/A^m)*(A^2)^j := by funext j; ring
  rw [he,countRisk_affine,countRisk_pow,pow_zero,one_mul,zero_add] at h
  rw [div_pow]
  simp only [zero_add,Nat.add_zero,sub_sub_cancel] at h ⊢
  simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using h

#print axioms countedReads_risk
#print axioms voteProb_bounds
#print axioms voteProb_upper_tilt
#print axioms voteProb_lower_tilt
end
end O35Formal

