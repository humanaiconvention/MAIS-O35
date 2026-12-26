import ExactTargetLP
open Set Finset
namespace O35Formal
noncomputable section

theorem dyadic_cap_between (n : ℕ) (hn : 0<n) : ∃ k : ℕ,n≤2^k ∧ 2^k≤2*n := by
  have hAux : ∀ j : ℕ,j≤2^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hp : 0<2^j := by positivity
      omega
  have hex : ∃ k : ℕ,n≤2^k := ⟨n,hAux n⟩
  let k := Nat.find hex
  have hk : n≤2^k := Nat.find_spec hex
  refine ⟨k,hk,?_⟩
  cases h : k with
  | zero => simp; omega
  | succ j =>
    have hj : ¬n≤2^j := Nat.find_min hex (show j<Nat.find hex by change j<k; omega)
    rw [pow_succ]
    omega

/-- A single public family of certified finite LP tests, one at each
dyadic cap. Every success is sound; some success has cap at most six
times any positive feasible original cap. All finite nets must be
supplied from the original public locus, not the unknown world. -/
theorem native_exact_target_sixfold_family (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0≤lam) (hδ : 0<δ) (hz : 0<ζ ∧ ζ<1/2) (hu : utilityAdmissible lam u)
    (D ε : ℝ) (hD : 0<D) (he : ε≤D/32)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : D≤nativeModelDistance m0 m1) :
    ∃ S : ℕ → Finset NativeLabel,∃ G : ℕ → Finset (World lam δ ζ u K),
      ∃ R : ℕ → Finset NativeReportSpace,
        (∀ k : ℕ, gridLPFeasible (S k) (G k) (R k) (ε-D*(ζ/(1-ζ))^(2^k)/512) (3*2^k) →
           nativeFeasible lam δ ζ u K ε (3*2^k)) ∧
        (∀ n : ℕ, 0<n → nativeFeasible lam δ ζ u K ε n →
          ∃ k : ℕ,3*2^k≤6*n ∧
            gridLPFeasible (S k) (G k) (R k) (ε-D*(ζ/(1-ζ))^(2^k)/512) (3*2^k)) := by
  classical
  have H (k : ℕ) := native_exact_target_finite_test lam δ ζ u K hlam hδ hz hu D ε hD he
    m0 m1 hm0 hm1 hsep (2^k)
  choose S G R hSGR using H
  refine ⟨S,G,R,fun k => (hSGR k).2,?_⟩
  intro n hn hf
  obtain ⟨k,hk,hk'⟩ := dyadic_cap_between n hn
  refine ⟨k,by omega,(hSGR k).1 (native_feasible_cap_mono hk hf)⟩

#print axioms dyadic_cap_between
#print axioms native_exact_target_sixfold_family
end
end O35Formal

