import SequenceExact
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def sequenceLPFeasible {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ r : ↥G → ℝ,(∀ i,r i≤ε) ∧ nativeSequenceFeas S G n 1 r

theorem native_finite_sequence_accuracy (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0≤lam) (hδ : 0<δ) (hz : 0≤ζ ∧ ζ<1/2) (hu : utilityAdmissible lam u)
    (n : ℕ) (s : ℝ) (hs : 0<s) :
    ∃ S : Finset NativeLabel,∃ G : Finset (World lam δ ζ u K),S.Nonempty ∧
      ∀ ε : ℝ,
        (nativeFeasible lam δ ζ u K ε n → sequenceLPFeasible S G (ε+s) n) ∧
        (sequenceLPFeasible S G ε n → nativeFeasible lam δ ζ u K (ε+s) n) := by
  classical
  obtain ⟨S,G,hG⟩ := native_finite_grid_accuracy lam δ ζ u K hlam hδ hz hu n s hs
  cases n with
  | zero =>
    let S' := insert (none : NativeLabel) S
    have hS' : S'.Nonempty := ⟨none,Finset.mem_insert_self _ _⟩
    have he (ε : ℝ) : gridFeasible S G ε 0 ↔ gridFeasible S' G ε 0 := by
      simp only [gridFeasible,treesWithin]
    refine ⟨S',G,hS',fun ε => ⟨?_,?_⟩⟩
    · intro hf
      exact (native_sequence_exact S' G hS' hlam hz 0 (ε+s)).1 ((he (ε+s)).1 ((hG ε).1 hf))
    · intro hf
      exact (hG ε).2 ((he ε).2 ((native_sequence_exact S' G hS' hlam hz 0 ε).2 hf))
  | succ n =>
    have hFeas : nativeFeasible lam δ ζ u K 1 (n+1) :=
      nativePure_feasible 1 (n+1) (idleTree none bareReport (n+1))
        (fun w => (nativeFullRisk_bounds w hlam hz (n+1) _).2)
    obtain ⟨μ,hwithin,hμ⟩ := (hG 1).1 hFeas
    have hS : S.Nonempty := by
      by_contra h
      rw [ae_iff] at hwithin
      have heq : {t : NativePurePolicy (n+1) | t∉treesWithin (↑S : Set NativeLabel) (n+1)}=Set.univ := by
        ext t
        simp only [Set.mem_setOf_eq,Set.mem_univ,true_iff]
        exact iff_true_intro (fun ht => h ⟨t.1,ht.1⟩)
      rw [heq,measure_univ] at hwithin
      norm_num at hwithin
    refine ⟨S,G,hS,fun ε => ⟨?_,?_⟩⟩
    · intro hf
      exact (native_sequence_exact S G hS hlam hz (n+1) (ε+s)).1 ((hG ε).1 hf)
    · intro hf
      exact (hG ε).2 ((native_sequence_exact S G hS hlam hz (n+1) ε).2 hf)

theorem native_exact_target_sequence_family (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0≤lam) (hδ : 0<δ) (hz : 0<ζ ∧ ζ<1/2) (hu : utilityAdmissible lam u)
    (D ε : ℝ) (hD : 0<D) (he : ε≤D/32)
    (m0 m1 : Model) (hm0 : m0∈K ∧ admissible lam m0) (hm1 : m1∈K ∧ admissible lam m1)
    (hsep : D≤nativeModelDistance m0 m1) :
    ∃ S : ℕ → Finset NativeLabel,∃ G : ℕ → Finset (World lam δ ζ u K),
       (∀ k,(S k).Nonempty) ∧
      (∀ k : ℕ,sequenceLPFeasible (S k) (G k) (ε-D*(ζ/(1-ζ))^(2^k)/512) (3*2^k) →
        nativeFeasible lam δ ζ u K ε (3*2^k)) ∧
      (∀ n : ℕ,0<n → nativeFeasible lam δ ζ u K ε n →
        ∃ k : ℕ,3*2^k≤6*n ∧
          sequenceLPFeasible (S k) (G k) (ε-D*(ζ/(1-ζ))^(2^k)/512) (3*2^k)) := by
  classical
  let s (k : ℕ) := D*(ζ/(1-ζ))^(2^k)/512
  have hp : 0<ζ/(1-ζ) := div_pos hz.1 (by linarith [hz.2])
  have hs (k : ℕ) : 0<s k := by dsimp [s]; positivity
  have H (k : ℕ) := native_finite_sequence_accuracy lam δ ζ u K hlam hδ ⟨hz.1.le,hz.2⟩ hu (3*2^k) (s k) (hs k)
  choose S G hS hLP using H
  refine ⟨S,G,hS,?_ ,?_⟩
  · intro k hk
    have h := (hLP k (ε-s k)).2 hk
    rwa [show ε-s k+s k=ε by ring] at h
  · intro n hn hf
    obtain ⟨k,hk,hk'⟩ := dyadic_cap_between n hn
    have hf' := native_feasible_cap_mono hk hf
    have hi := native_strict_target_improvement lam δ ζ u K hlam hδ hz hu (2^k) D ε hD he
      m0 m1 hm0 hm1 hsep hf'
    have hn' : 2^k+2^k+2^k=3*2^k := by omega
    rw [hn'] at hi
    have h' : nativeFeasible lam δ ζ u K (ε-2*s k) (3*2^k) := by
      obtain ⟨μ,hμ⟩ := hi
      refine ⟨μ,fun w => ?_⟩
      have hh := hμ w
      dsimp [s]
      have hpos : 0≤D*(ζ/(1-ζ))^(2^k) := by positivity
      linarith
    have h := (hLP k (ε-2*s k)).1 h'
    rw [show ε-2*s k+s k=ε-s k by ring] at h
    exact ⟨k,by omega,h⟩

#print axioms native_finite_sequence_accuracy
#print axioms native_exact_target_sequence_family
end
end O35Formal

