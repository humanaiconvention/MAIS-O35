import Reverse
import PathScalar
namespace O35Formal
noncomputable section

theorem envelopeValue_le_step {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (k : ℕ) (z : Option ↥S → ℝ) (hzn : priorNonneg z) (q : NativeLabel) :
    envelopeValue S c (k+1) z ≤ priceAt (auxPrice c) z q +
      envelopeValue S c k (splitPrior (auxMean S) z q false) +
      envelopeValue S c k (splitPrior (auxMean S) z q true) := by
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨a,ha⟩ := envelopeValue_near S c k (splitPrior (auxMean S) z q false) (e/2) (by positivity)
  obtain ⟨b,hb⟩ := envelopeValue_near S c k (splitPrior (auxMean S) z q true) (e/2) (by positivity)
  have h := envelopeValue_le hlam hz S c hc (k+1) z hzn (q,a,b)
  have hh := pureValue_step S c k z (show NativePurePolicy (k+1) from (q,a,b))
  change pureValue S c (k+1) z (q,a,b) = priceAt (auxPrice c) z q + pureValue S c k (splitPrior (auxMean S) z q false) a + pureValue S c k (splitPrior (auxMean S) z q true) b at hh
  linarith

def nativeVelocity {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (k : ℕ)
    (z : Option ↥S → ℝ) : ℝ := envelopeValue S c k z - envelopeValue S c (k+1) z

theorem nativeVelocity_nonneg {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q) (hi : c none=0)
    (k : ℕ) (z : Option ↥S → ℝ) (hzn : priorNonneg z) :
    0 ≤ nativeVelocity S c k z := sub_nonneg.mpr (envelopeValue_antitone_step hlam hz S c hc hi k z hzn)

/-- Native Bellman interpolation supplies the exact local acquisition inequality
with a single common rational first query for both ends of the segment. -/
theorem native_segment_necessity {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (k : ℕ) (z : Option ↥S → ℝ) (hzn : priorNonneg z) (s e : ℝ)
    (hs : 0 ≤ s ∧ s ≤ 1) (he : 0 < e) :
    ∃ q : NativeLabel,
      let z0 := splitPrior (auxMean S) z q false
      let z1 := splitPrior (auxMean S) z q true
      let H := fun w => (1-s)*envelopeValue S c k w+s*envelopeValue S c (k+1) w
      (1-s)*nativeVelocity S c k z-e ≤
        defic H z z0 z1 (priceAt (auxPrice c) z q) -
        s*(nativeVelocity S c k z0+nativeVelocity S c k z1) := by
  obtain ⟨q,hq⟩ := envelopeValue_step hlam hz S c hc k z hzn e he
  refine ⟨q,?_⟩
  dsimp only
  apply bellman_segment_interpolation (envelopeValue S c k)
    (envelopeValue S c (k+1)) (nativeVelocity S c k) _ _ _ _ s e hs
  · unfold nativeVelocity defic
    linarith
  · unfold nativeVelocity defic
    linarith

#print axioms envelopeValue_le_step
#print axioms nativeVelocity_nonneg
#print axioms native_segment_necessity
end
end O35Formal
