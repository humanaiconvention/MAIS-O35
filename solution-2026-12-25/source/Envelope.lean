import Mixture
import Padding

open Set
namespace O35Formal
noncomputable section

def auxMean {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) : Option ↥S → NativeLabel → ℝ
  | none => fun _ => 1/2
  | some w => nativeLabelMean w.val

def auxLoss {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) : Option ↥S → NativeReportSpace → ℝ
  | none => fun _ => 0
  | some w => nativeReportLoss w.val.truth

def auxPrice {W : Type} (c : NativeLabel → ℝ) : Option W → NativeLabel → ℝ
  | none => c
  | some _ => fun _ => 0

theorem auxMean_bounds {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hz : 0 ≤ ζ ∧ ζ < 1/2) (S : Finset (World lam δ ζ u K)) :
    ∀ i q, 0 ≤ auxMean S i q ∧ auxMean S i q ≤ 1 := by
  intro i q
  cases i with
  | none => norm_num [auxMean]
  | some w => exact nativeLabelMean_bounds w.val hz q

def NativeEnvelope {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ H : ℕ → (Option ↥S → ℝ) → ℝ,
    (∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
       ∃ y : NativeReportSpace, (∑ i, z i * auxLoss S i y) ≤ H 0 z+e) ∧
    (∀ k z, k < n → priorNonneg z → ∀ e : ℝ, 0 < e →
       ∃ q : NativeLabel, priceAt (auxPrice c) z q +
         H k (splitPrior (auxMean S) z q false) +
         H k (splitPrior (auxMean S) z q true) ≤ H (k+1) z+e) ∧
    (∀ z, priorNonneg z → H n z ≤ ∑ i, z i*nativeTarget ε i)

theorem native_envelopes_to_uniform (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q) (hi : c none=0)
    (hco : ∀ R : ℝ, {q | c q ≤ R}.Finite)
    (henv : ∀ S : Finset (World lam δ ζ u K), NativeEnvelope S c ε n) :
    nativeFeasible lam δ ζ u K ε n := by
  classical
  apply native_finite_prior_to_uniform lam δ ζ u K hlam hz ε n c hc hco
  intro S z hz0 e he
  obtain ⟨H,hbase,hstep,htarget⟩ := henv S
  have hcompile : ∀ k, k ≤ n → ∀ z, priorNonneg z → ∀ e : ℝ, 0 < e →
      ∃ t : Tree NativeLabel NativeReportSpace, depth t ≤ k ∧
        bval (auxMean S) (auxLoss S) (auxPrice c) t z ≤ H k z+e := by
    intro k
    induction k with
    | zero =>
      intro hk z hz e he
      obtain ⟨y,hy⟩ := hbase z hz e he
      exact ⟨.leaf y,by simp [depth],by simpa [bval] using hy⟩
    | succ k ih =>
      intro hk z hz0 e he
      have he' : 0 < e/3 := by linarith
      obtain ⟨q,hq⟩ := hstep k z (by omega) hz0 (e/3) he'
      obtain ⟨a,ha,hav⟩ := ih (by omega) (splitPrior (auxMean S) z q false)
        (splitPrior_nonneg (auxMean S) (auxMean_bounds hz S) z hz0 q false) (e/3) he'
      obtain ⟨b,hb,hbv⟩ := ih (by omega) (splitPrior (auxMean S) z q true)
        (splitPrior_nonneg (auxMean S) (auxMean_bounds hz S) z hz0 q true) (e/3) he'
      refine ⟨.read q a b,?_,?_⟩
      · simp only [depth]
        omega
      · simp only [bval]
        linarith
  obtain ⟨t,hd,ht⟩ := hcompile n (le_refl n) z hz0 e he
  refine ⟨padTree none n t,?_⟩
  have heq : (∑ i, z i * nativeConstraint (S:=S) c (padTree none n t) i) =
      bval (auxMean S) (auxLoss S) (auxPrice c) t z := by
    rw [bval_actual_persistent_tree]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    cases i with
    | none =>
      exact padFairCost c none hi n t hd
    | some w =>
      simp only [nativeConstraint,nativeFullRisk,auxMean,auxLoss,auxPrice,pricedRisk_zero_price]
      exact padRisk _ _ none n t hd
  rw [heq]
  linarith [htarget z hz0]

#print axioms auxMean_bounds
#print axioms native_envelopes_to_uniform
end
end O35Formal

