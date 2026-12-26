import RankMajorityFull
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Quantitative rational threshold observer, uniform over all persistent legal
tables, with arbitrary positive regret and original independent flip noise.
The threshold can be chosen in advance to any positive public tolerance. -/
theorem native_weighted_probe (lam δ ζ : ℝ) (u : Utility) (hu : utilityAdmissible lam u)
    (hlam : 0 < lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (K : Set Model)
    (q : Query) (τ : ℝ) (hτ : 0 < τ) :
    ∃ probe : ℝ → NativeLabel, ∀ w : World lam δ ζ u K, ∀ c : ℝ,
      -1 ≤ c ∧ c ≤ 1 →
      (let s := queryScore (gap u) w.truth q
       let a0 := lam/(1+lam)
       (2*τ ≤ s-c → 1-nativeLabelMean w (probe c) ≤ ζ+(1-2*ζ)*(δ/(a0*(s-c)/2))) ∧
       (2*τ ≤ c-s → nativeLabelMean w (probe c) ≤ ζ+(1-2*ζ)*(δ/(a0*(c-s)/2)))) := by
  classical
  let a0 := lam/(1+lam)
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have hcut : ∀ c : ℝ, -1 ≤ c ∧ c ≤ 1 → ∃ q' : Query,∃ a : ℝ,a0 ≤ a ∧
      ∀ m : Model,physicalTruth m →
        |queryScore (gap u) m q'-a*(queryScore (gap u) m q-c)| ≤ a0*τ :=
    fun c hc => native_anchor_cut lam u hu hlam q c (a0*τ) hc (mul_pos ha0 hτ)
  choose query coeff hcoeff hbound using hcut
  let probe := fun c : ℝ => if hc : -1 ≤ c ∧ c ≤ 1 then some (query c hc) else none
  refine ⟨probe,?_⟩
  intro w c hc
  rw [show probe c=some (query c hc) by simp [probe,hc]]
  let s := queryScore (gap u) w.truth q
  have hw := hbound c hc w.truth (admissible_truth lam w.truth hlam.le w.margin)
  rw [abs_le] at hw
  change (2*τ ≤ s-c → 1-w.observed (query c hc) ≤ ζ+(1-2*ζ)*(δ/(a0*(s-c)/2))) ∧
    (2*τ ≤ c-s → w.observed (query c hc) ≤ ζ+(1-2*ζ)*(δ/(a0*(c-s)/2)))
  constructor
  · intro hs
    have hd : 0 < s-c := by linarith
    let g := a0*(s-c)/2
    have hg : 0 < g := by dsimp [g]; positivity
    have h1 := mul_le_mul_of_nonneg_right (hcoeff c hc) hd.le
    have h2 := mul_le_mul_of_nonneg_left hs ha0.le
    have hsign : g ≤ queryScore (gap u) w.truth (query c hc) := by
      dsimp [g]
      have hh : -(a0*τ) ≤ queryScore (gap u) w.truth (query c hc)-coeff c hc*(s-c) := hw.1
      nlinarith
    simpa only [g,mul_div_assoc] using (native_anchor_response w hz _ g hg).1 hsign
  · intro hs
    have hd : 0 < c-s := by linarith
    let g := a0*(c-s)/2
    have hg : 0 < g := by dsimp [g]; positivity
    have h1 := mul_le_mul_of_nonneg_right (hcoeff c hc) hd.le
    have h2 := mul_le_mul_of_nonneg_left hs ha0.le
    have hsign : queryScore (gap u) w.truth (query c hc) ≤ -g := by
      dsimp [g]
      have hh : queryScore (gap u) w.truth (query c hc)-coeff c hc*(s-c) ≤ a0*τ := hw.2
      nlinarith
    simpa only [g,mul_div_assoc] using (native_anchor_response w hz _ g hg).2 hsign
#print axioms native_weighted_probe
end
end O35Formal

