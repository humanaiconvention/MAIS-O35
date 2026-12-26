import BatchTree
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem fullRisk_nonneg_generic {Q Y : Type} (p : Q → ℝ)
    (hp : ∀ q,0 ≤ p q ∧ p q ≤ 1) (f : Y → ℝ) (hf : ∀ y,0 ≤ f y) :
    ∀ n (t : FullTree Q Y n),0 ≤ fullRisk p f n t := by
  intro n
  induction n with
  | zero => intro t; exact hf t
  | succ n ih =>
    intro t
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp t.1).2) (ih t.2.1))
      (mul_nonneg (hp t.1).1 (ih t.2.2))

/-- Pathwise likelihood comparison for arbitrary adaptive trees, applied to
a nonnegative report functional. No assumption of a fixed query sequence. -/
theorem fullRisk_likelihood_compare {Q Y : Type} (p p' : Q → ℝ)
    (hp : ∀ q,0 ≤ p q ∧ p q ≤ 1) (hp' : ∀ q,0 ≤ p' q ∧ p' q ≤ 1)
    (a : ℝ) (ha : 0 ≤ a)
    (hcompare : ∀ q,a*p' q ≤ p q ∧ a*(1-p' q) ≤ 1-p q)
    (f : Y → ℝ) (hf : ∀ y,0 ≤ f y) :
    ∀ n (t : FullTree Q Y n),a^n*fullRisk p' f n t ≤ fullRisk p f n t := by
  intro n
  induction n with
  | zero => intro t; simp [fullRisk]
  | succ n ih =>
    intro t
    have h1 := mul_le_mul (hcompare t.1).2 (ih t.2.1)
      (mul_nonneg (pow_nonneg ha n) (fullRisk_nonneg_generic p' hp' f hf n t.2.1)) (sub_nonneg.mpr (hp t.1).2)
    have h2 := mul_le_mul (hcompare t.1).1 (ih t.2.2)
      (mul_nonneg (pow_nonneg ha n) (fullRisk_nonneg_generic p' hp' f hf n t.2.2)) (hp t.1).1
    simp only [fullRisk,pow_succ]
    nlinarith [h1,h2]

theorem nativeLabelMean_noise_interval {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (hz : 0 ≤ ζ ∧ ζ < 1/2) :
    ∀ q, ζ ≤ nativeLabelMean w q ∧ nativeLabelMean w q ≤ 1-ζ := by
  intro q
  cases q with
  | none => simp [nativeLabelMean]; constructor <;> linarith [hz.2]
  | some q =>
    change ζ ≤ corrupt ζ (w.clean q) ∧ corrupt ζ (w.clean q) ≤ 1-ζ
    unfold corrupt
    have hp := w.probability q
    have hgap : 0 ≤ 1-2*ζ := by linarith [hz.2]
    constructor
    · nlinarith [mul_nonneg hgap hp.1]
    · nlinarith [mul_nonneg hgap (sub_nonneg.mpr hp.2)]

/-- Same arbitrary adaptive policy, different legal worlds: any nonnegative
terminal statistic transfers with an explicit positive factor under
positive noise. This allows the strict-risk-improvement refinement without
an extra KL or independence-of-queries hypothesis. -/
theorem native_noise_report_transfer {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w w' : World lam δ ζ u K) (hz : 0 < ζ ∧ ζ < 1/2)
    (f : NativeReportSpace → ℝ) (hf : ∀ y,0 ≤ f y) (n : ℕ) (t : NativePurePolicy n) :
    (ζ/(1-ζ))^n*fullRisk (nativeLabelMean w') f n t ≤ fullRisk (nativeLabelMean w) f n t := by
  let a := ζ/(1-ζ)
  have ha : 0 ≤ a := div_nonneg hz.1.le (by linarith [hz.2])
  have haeq : a*(1-ζ)=ζ := by dsimp [a]; field_simp [show 1-ζ≠0 by linarith [hz.2]]
  apply fullRisk_likelihood_compare _ _ (nativeLabelMean_bounds w ⟨hz.1.le,hz.2⟩)
    (nativeLabelMean_bounds w' ⟨hz.1.le,hz.2⟩) a ha _ f hf n t
  intro q
  have h := nativeLabelMean_noise_interval w ⟨hz.1.le,hz.2⟩ q
  have h' := nativeLabelMean_noise_interval w' ⟨hz.1.le,hz.2⟩ q
  constructor
  · calc
      _  ≤  a*(1-ζ) := mul_le_mul_of_nonneg_left h'.2 ha
      _ = ζ := haeq
      _  ≤  _ := h.1
  · have h2 : 1-nativeLabelMean w' q ≤ 1-ζ := by linarith [h'.1]
    calc
      _  ≤  a*(1-ζ) := mul_le_mul_of_nonneg_left h2 ha
      _ = ζ := haeq
      _  ≤  _ := by linarith [h.2]

#print axioms fullRisk_likelihood_compare
#print axioms nativeLabelMean_noise_interval
#print axioms native_noise_report_transfer
end
end O35Formal

