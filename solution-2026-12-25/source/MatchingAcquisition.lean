import ControlledPath

open Set MeasureTheory Filter
namespace O35Formal
noncomputable section

theorem envelopeValue_bounds {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q) (hi : c none=0)
    (k : ℕ) (z : Option ↥S → ℝ) (hzn : priorNonneg z) :
    0 ≤ envelopeValue S c k z ∧ envelopeValue S c k z ≤ ∑ i,z i := by
  constructor
  · unfold envelopeValue
    apply le_csInf (show (Set.range (pureValue S c k z)).Nonempty from ⟨_,idleTree none bareReport k,rfl⟩)
    rintro _ ⟨t,rfl⟩
    exact pureValue_nonneg hlam hz S c hc k z hzn t
  · have h := envelopeValue_le hlam hz S c hc k z hzn (padTree none k (fullToTree 0 bareReport))
    have hpad := pureValue_pad S c hi 0 k (by omega) z (show NativePurePolicy 0 from bareReport)
    change pureValue S c k z (padTree none k (fullToTree 0 bareReport)) = pureValue S c 0 z bareReport at hpad
    rw [hpad] at h
    refine h.trans ?_
    rw [pureValue_zero]
    apply Finset.sum_le_sum
    intro i hi'
    have h' : auxLoss S i bareReport ≤ 1 := by
      cases i with
      | none => simp [auxLoss]
      | some w => exact (nativeFullRisk_bounds w.val hlam hz 0 bareReport).2
    simpa using mul_le_mul_of_nonneg_left h' (hzn i)

theorem pureValue_half {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ)
    (k : ℕ) (z : Option ↥S → ℝ) (t : NativePurePolicy k) :
    pureValue S c k (fun i => z i/2) t = pureValue S c k z t/2 := by
  unfold pureValue
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem envelopeValue_half {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (S : Finset (World lam δ ζ u K)) (c : NativeLabel → ℝ) (hc : ∀ q, 0 ≤ c q)
    (k : ℕ) (z : Option ↥S → ℝ) (hzn : priorNonneg z) :
    envelopeValue S c k (fun i => z i/2) = envelopeValue S c k z/2 := by
  have hh : priorNonneg (fun i => z i/2) := fun i => div_nonneg (hzn i) (by norm_num)
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro e he
    obtain ⟨t,ht⟩ := envelopeValue_near S c k z (2*e) (by positivity)
    have h := envelopeValue_le hlam hz S c hc k (fun i => z i/2) hh t
    rw [pureValue_half] at h
    linarith
  · unfold envelopeValue
    apply le_csInf (show (Set.range (pureValue S c k (fun i => z i/2))).Nonempty from ⟨_,idleTree none bareReport k,rfl⟩)
    rintro _ ⟨t,rfl⟩
    rw [pureValue_half]
    exact div_le_div_of_nonneg_right (envelopeValue_le hlam hz S c hc k z hzn t) (by norm_num)

def unitArcVelocity (n : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (Ioo (k:ℝ) ((k:ℝ)+1)).indicator (fun _ => v k) t

theorem unitArcVelocity_eq (n k : ℕ) (hk : k < n) (v : ℕ → ℝ) (t : ℝ)
    (ht : (k:ℝ) < t ∧ t < (k:ℝ)+1) :
    unitArcVelocity n v t = v k := by
  unfold unitArcVelocity
  rw [Finset.sum_eq_single k]
  · exact indicator_of_mem (s := Ioo (k:ℝ) ((k:ℝ)+1)) ht (fun _ : ℝ => v k)
  · intro j hj hjk
    apply indicator_of_notMem (f := fun _ : ℝ => v j)
    intro h
    have hjk' : j<k ∨ k<j := lt_or_gt_of_ne hjk
    rcases hjk' with hlt|hgt
    · have hle : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
      linarith [h.2,ht.1,hle]
    · have h' : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
      linarith [h.1,ht.2]
  · simp [hk]

theorem unitArcVelocity_integrable (n : ℕ) (v : ℕ → ℝ) :
    Integrable (unitArcVelocity n v) volume := by
  unfold unitArcVelocity
  apply integrable_finsetSum
  intro k hk
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
  apply integrableOn_const
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top
  simp

theorem unitArcVelocity_integral (n k : ℕ) (hk : k < n) (v : ℕ → ℝ)
    (a b : ℝ) (ha : (k:ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ (k:ℝ)+1) :
    (∫ t in a..b, unitArcVelocity n v t) = (b-a)*v k := by
  have hEq : (∫ t in a..b, unitArcVelocity n v t) = ∫ _ in a..b, v k := by
    apply intervalIntegral.integral_congr_ae
    have hnull : ∀ᵐ t : ℝ ∂volume, t ≠ (k:ℝ)+1 := by
      rw [ae_iff]
      simp
    filter_upwards [hnull] with t ht hmem
    rw [uIoc_of_le hab] at hmem
    exact unitArcVelocity_eq n k hk v t ⟨ha.trans_lt hmem.1,lt_of_le_of_ne (hmem.2.trans hb) ht⟩
  rw [hEq,intervalIntegral.integral_const,smul_eq_mul]

theorem unitArcVelocity_prefix (n : ℕ) (v : ℕ → ℝ) :
    ∀ k : ℕ, k ≤ n →
      (∫ t in (0:ℝ)..(k:ℝ), unitArcVelocity n v t) = ∑ i ∈ Finset.range k, v i := by
  intro k
  induction k with
  | zero => intro h; simp
  | succ k ih =>
    intro h
    rw [Finset.sum_range_succ,← ih (by omega)]
    have hI := unitArcVelocity_integrable n v
    rw [show ((k+1:ℕ):ℝ) = (k:ℝ)+1 by push_cast; ring]
    rw [← intervalIntegral.integral_add_adjacent_intervals hI.intervalIntegrable hI.intervalIntegrable]
    rw [unitArcVelocity_integral n k (by omega) v _ _ le_rfl (by linarith) le_rfl]
    ring

#print axioms envelopeValue_bounds
#print axioms pureValue_half
#print axioms envelopeValue_half
#print axioms unitArcVelocity_eq
#print axioms unitArcVelocity_integrable
#print axioms unitArcVelocity_integral
#print axioms unitArcVelocity_prefix
end
end O35Formal
open Set MeasureTheory Filter
namespace O35Formal
noncomputable section

def arcH (n : ℕ) (U : ℕ → ℝ) (t : ℝ) : ℝ :=
  U 0 - ∫ s in (0:ℝ)..t, unitArcVelocity n (fun k => U k-U (k+1)) s

theorem sum_telescope (U : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k,(U i-U (i+1))) = U 0-U k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; ring

theorem arcH_grid (n k : ℕ) (hk : k ≤ n) (U : ℕ → ℝ) :
    arcH n U k = U k := by
  unfold arcH
  rw [unitArcVelocity_prefix n _ k hk,sum_telescope]
  ring

theorem arcH_linear (n k : ℕ) (hk : k < n) (U : ℕ → ℝ) (t : ℝ)
    (hkt : (k:ℝ) ≤ t) (ht : t ≤ (k:ℝ)+1) :
    arcH n U t = (1-(t-k))*U k+(t-k)*U (k+1) := by
  unfold arcH
  have hI := unitArcVelocity_integrable n (fun k => U k-U (k+1))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=(k:ℝ)) hI.intervalIntegrable hI.intervalIntegrable]
  rw [unitArcVelocity_prefix n _ k (by omega),sum_telescope,
    unitArcVelocity_integral n k hk _ _ _ le_rfl hkt ht]
  ring

theorem arcH_integral (n : ℕ) (U : ℕ → ℝ) (a b : ℝ) :
    arcH n U a-arcH n U b = ∫ t in a..b,unitArcVelocity n (fun k => U k-U (k+1)) t := by
  unfold arcH
  have hI := unitArcVelocity_integrable n (fun k => U k-U (k+1))
  have h := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=a) (c:=b) hI.intervalIntegrable hI.intervalIntegrable
  linarith

theorem arcH_half (n : ℕ) (U W : ℕ → ℝ) (h : ∀ k,W k=U k/2) (t : ℝ) :
    arcH n W t = arcH n U t/2 := by
  have hh : (fun s => unitArcVelocity n (fun k => W k-W (k+1)) s) =
      fun s => unitArcVelocity n (fun k => U k-U (k+1)) s*(1/2) := by
    funext s
    unfold unitArcVelocity
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hi' : s ∈ Ioo (i:ℝ) ((i:ℝ)+1)
    · simp [hi',h]; ring
    · simp [hi']
  unfold arcH
  rw [hh,intervalIntegral.integral_mul_const,h]
  ring

theorem unitArcVelocity_bound (n : ℕ) (v : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ k, k<n → 0 ≤ v k ∧ v k ≤ M) (t : ℝ) :
    0 ≤ unitArcVelocity n v t ∧ unitArcVelocity n v t ≤ n*M := by
  unfold unitArcVelocity
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    by_cases hs : t ∈ Ioo (i:ℝ) ((i:ℝ)+1)
    · simpa [hs] using (hb i (Finset.mem_range.mp hi)).1
    · simp [hs]
  · calc
      _ ≤ ∑ _ ∈ Finset.range n,M := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hs : t ∈ Ioo (i:ℝ) ((i:ℝ)+1)
        · simpa [hs] using (hb i (Finset.mem_range.mp hi)).2
        · simpa [hs] using hM
      _ = n*M := by simp

theorem arcH_lipschitz (n : ℕ) (U : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k, k<n → 0 ≤ U k-U (k+1) ∧ U k-U (k+1) ≤ M) (a b : ℝ) :
    |arcH n U a-arcH n U b| ≤ n*M*|a-b| := by
  rw [arcH_integral]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (C:=(n:ℝ)*M) (f:=unitArcVelocity n (fun k => U k-U (k+1)))
      (fun t _ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (unitArcVelocity_bound n _ M hM hb t).1]
        exact (unitArcVelocity_bound n _ M hM hb t).2)
  rw [Real.norm_eq_abs, abs_sub_comm b a] at h
  exact h

def nonintegerTime : Set ℝ := (Set.range (fun k : ℕ => (k:ℝ)))ᶜ

theorem nonintegerTime_floor (t : ℝ) (ht : t ∈ nonintegerTime) (h0 : 0 ≤ t) :
    (⌊t⌋₊:ℝ) < t ∧ t < (⌊t⌋₊:ℝ)+1 := by
  refine ⟨lt_of_le_of_ne (Nat.floor_le h0) ?_,Nat.lt_floor_add_one t⟩
  intro h
  exact ht ⟨⌊t⌋₊,h⟩

theorem nonintegerTime_dense (a b : ℝ) (hab : a<b) :
    ∃ t ∈ nonintegerTime, t ∈ Ioo a b := by
  by_contra! h
  have hsub : Ioo a b ⊆ Set.range (fun k : ℕ => (k:ℝ)) := by
    intro t ht
    by_contra hn
    exact h t hn ht
  have hm := measure_mono_null hsub ((Set.countable_range (fun k : ℕ => (k:ℝ))).measure_zero volume)
  rw [Real.volume_Ioo] at hm
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) hm

theorem nonintegerTime_ae (a b : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ nonintegerTime ∩ Ioo a b := by
  have hn : ∀ᵐ t : ℝ ∂volume, t ∈ nonintegerTime := by
    rw [ae_iff]
    have hset : {t : ℝ | t ∉ nonintegerTime} = Set.range (fun k : ℕ => (k:ℝ)) := by ext t; simp [nonintegerTime]
    rw [hset]
    exact (Set.countable_range (fun k : ℕ => (k:ℝ))).measure_zero volume
  have ha : ∀ᵐ t : ℝ ∂volume, t ≠ a := by rw [ae_iff]; simp
  have hb : ∀ᵐ t : ℝ ∂volume, t ≠ b := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hn,ae_restrict_of_ae ha,ae_restrict_of_ae hb,
    ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t hnt hat hbt ht
  exact ⟨hnt,⟨lt_of_le_of_ne ht.1 (Ne.symm hat),lt_of_le_of_ne ht.2 hbt⟩⟩

theorem logDist_le_one (a b : ℝ) : logDist a b ≤ 1 := by
  unfold logDist
  split <;> split <;> simp

theorem logDist_self (a : ℝ) : logDist a a = 0 := by
  by_cases h : a=0 <;> simp [logDist,h]

#print axioms arcH_grid
#print axioms arcH_linear
#print axioms arcH_integral
#print axioms arcH_half
#print axioms unitArcVelocity_bound
#print axioms arcH_lipschitz
#print axioms nonintegerTime_floor
#print axioms nonintegerTime_dense
#print axioms nonintegerTime_ae
#print axioms logDist_le_one
#print axioms logDist_self
end
end O35Formal
open Set MeasureTheory Filter
namespace O35Formal
noncomputable section

theorem nativeFeasible_to_controlled_paths (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (hf : nativeFeasible lam δ ζ u K ε n) :
    ∃ c : NativeLabel → ℝ, (∀ q, 0 ≤ c q) ∧ c none=0 ∧
      (∀ q,q ≠ none → 0 < c q) ∧ (∀ R : ℝ, {q | c q ≤ R}.Finite) ∧
      ∀ S : Finset (World lam δ ζ u K), ∃ P : NativeControlledPath S c ε, P.clock P.T ≤ 4*n := by
  obtain ⟨μ,hμ⟩ := hf
  obtain ⟨c,hc,hi,hpos,hco,hcost⟩ := native_coercive_gauge_exists n μ
  refine ⟨c,hc,hi,hpos,hco,?_⟩
  intro S
  let U := fun (z : Option ↥S → ℝ) (k : ℕ) => envelopeValue S c k z
  let H := fun t z => arcH n (U z) t
  let v := fun t z => unitArcVelocity n (fun k => nativeVelocity S c k z) t
  let α := fun t : ℝ => 1-(t-(⌊t⌋₊:ℝ))
  let A := fun t : ℝ => t+(⌊t⌋₊:ℝ)
  let V := fun t : ℝ => (⌊t⌋₊:ℝ)
  have hvel : ∀ z, priorNonneg z → ∀ k, k<n → 0 ≤ nativeVelocity S c k z ∧
      nativeVelocity S c k z ≤ ∑ i,z i := by
    intro z hzn k hk
    refine ⟨nativeVelocity_nonneg hlam hz S c hc hi k z hzn,?_⟩
    unfold nativeVelocity
    linarith [(envelopeValue_bounds hlam hz S c hc hi k z hzn).2,
      (envelopeValue_bounds hlam hz S c hc hi (k+1) z hzn).1]
  have hLip : ∀ z, priorNonneg z → ∀ a b, |H a z-H b z| ≤ n*(∑ i,z i)*|a-b| := by
    intro z hzn a b
    apply arcH_lipschitz n (U z) (∑ i,z i) (Finset.sum_nonneg (fun i _ => hzn i))
    exact hvel z hzn
  have hfloor : ∀ t ∈ nonintegerTime, t ∈ Icc 0 (n:ℝ) →
      ⌊t⌋₊ < n ∧ (⌊t⌋₊:ℝ) < t ∧ t < (⌊t⌋₊:ℝ)+1 := by
    intro t ht ht'
    have h := nonintegerTime_floor t ht ht'.1
    have hlt : t < (n:ℝ) := lt_of_le_of_ne ht'.2 (fun he => ht ⟨n,he.symm⟩)
    exact ⟨(Nat.floor_lt ht'.1).2 hlt,h⟩
  have hv_eq : ∀ t ∈ nonintegerTime, t ∈ Icc 0 (n:ℝ) → ∀ z,
      v t z=nativeVelocity S c ⌊t⌋₊ z := by
    intro t ht ht' z
    have hh := hfloor t ht ht'
    exact unitArcVelocity_eq n ⌊t⌋₊ hh.1 _ t hh.2
  have hαrange : ∀ t ∈ Icc 0 (n:ℝ), 0 ≤ α t ∧ α t ≤ 1 := by
    intro t ht
    dsimp [α]
    constructor <;> linarith [Nat.floor_le ht.1,Nat.lt_floor_add_one t]
  let P : NativeControlledPath S c ε := {
    T := n
    T_nonneg := by positivity
    H := H
    v := v
    α := α
    A := A
    V := V
    regular := nonintegerTime
    A_mono := by
      intro s hs t ht hst
      dsimp [A]
      have h : (⌊s⌋₊:ℝ) ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast Nat.floor_mono hst
      linarith
    V_mono := by
      intro s hs t ht hst
      dsimp [V]
      exact_mod_cast Nat.floor_mono hst
    A_nonneg := by intro t ht; dsimp [A]; exact add_nonneg ht.1 (by positivity)
    V_nonneg := by intro t ht; dsimp [V]; positivity
    regular_dense := by intro a b ha hab hb; exact nonintegerTime_dense a b hab
    regular_ae := by intro a b ha hab hb; exact nonintegerTime_ae a b
    base := by intro z hzn; simpa [H,U] using arcH_grid n 0 (by omega) (U z)
    target := by
      intro z hzn
      change arcH n (U z) n ≤ _
      rw [arcH_grid n n le_rfl (U z)]
      exact envelopeValue_target hlam hz S c hc n μ ε hcost hμ z hzn
    half := by
      intro t ht z hzn
      apply arcH_half n (U z) (U (fun i => z i/2))
      intro k
      exact envelopeValue_half hlam hz S c hc k z hzn
    v_nonneg := by
      intro t ht ht' z hzn
      rw [hv_eq t ht ht' z]
      exact (hvel z hzn _ (hfloor t ht ht').1).1
    α_range := by intro t ht ht'; exact hαrange t ht'
    α_control := by
      intro s hs t ht hs' ht' hst
      have hf : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
      by_cases heq : ⌊s⌋₊=⌊t⌋₊
      · dsimp [α,A]; rw [heq]; rw [abs_le]; constructor <;> linarith
      · have hcast : (⌊s⌋₊:ℝ)+1 ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast (show ⌊s⌋₊+1 ≤ ⌊t⌋₊ by omega)
        have hs0 := hαrange s hs'
        have ht0 := hαrange t ht'
        have hA : 1 ≤ A t-A s := by dsimp [A]; linarith
        rw [abs_le]
        exact ⟨by linarith [hs0.2,ht0.1],by linarith [hs0.1,ht0.2]⟩
    v_control := by
      intro s hs t ht hs' ht' hst z hzn
      rw [hv_eq s hs hs' z,hv_eq t ht ht' z]
      have hf : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
      by_cases heq : ⌊s⌋₊=⌊t⌋₊
      · simp [V,heq,logDist_self]
      · have hcast : (⌊s⌋₊:ℝ)+1 ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast (show ⌊s⌋₊+1 ≤ ⌊t⌋₊ by omega)
        have hV : 1 ≤ V t-V s := by dsimp [V]; linarith
        exact ⟨(logDist_le_one _ _).trans hV,(logDist_le_one _ _).trans hV⟩
    integrable := by intro a b ha hab hb z hzn; exact (unitArcVelocity_integrable n _).intervalIntegrable
    integral_eq := by intro a b ha hab hb z hzn; exact arcH_integral n (U z) a b
    continuous_splits := by
      intro a ha z hzn e he
      let M := (n:ℝ)*(∑ i,z i)
      have hM : 0 ≤ M := mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hzn i))
      refine ⟨e/(M+1),by positivity,?_⟩
      intro t ht hta q
      have h0 : |H t z-H a z| ≤ M*|t-a| := hLip z hzn t a
      have hE : M*|t-a| ≤ e := by
        have hp : 0 < M+1 := by linarith
        have h := (lt_div_iff₀ hp).1 hta
        nlinarith [abs_nonneg (t-a)]
      refine ⟨h0.trans hE,?_⟩
      have hsplit : ∀ b : Bool, (∑ i,splitPrior (auxMean S) z q b i) ≤ ∑ i,z i := by
        intro b
        apply Finset.sum_le_sum
        intro i hi
        unfold splitPrior bitMass
        cases b <;> simp only [Bool.false_eq_true,if_false,if_true]
        · nlinarith [hzn i,(auxMean_bounds hz S i q).1]
        · nlinarith [hzn i,(auxMean_bounds hz S i q).2]
      have hh : ∀ b : Bool, |H t (splitPrior (auxMean S) z q b)-H a (splitPrior (auxMean S) z q b)| ≤ e := by
        intro b
        refine (hLip _ (splitPrior_nonneg _ (auxMean_bounds hz S) z hzn q b) t a).trans ?_
        have h := mul_le_mul_of_nonneg_left (hsplit b) (show 0 ≤ (n:ℝ) by positivity)
        exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans hE
      exact ⟨hh false,hh true⟩
    local_ineq := by
      intro t ht ht' z hzn e he
      have hh := hfloor t ht ht'
      have hs : 0 ≤ t-(⌊t⌋₊:ℝ) ∧ t-(⌊t⌋₊:ℝ) ≤ 1 := by constructor <;> linarith [hh.2.1,hh.2.2]
      obtain ⟨q,hq⟩ := native_segment_necessity hlam hz S c hc ⌊t⌋₊ z hzn (t-(⌊t⌋₊:ℝ)) e hs he
      refine ⟨q,?_⟩
      dsimp only at hq
      have hH : H t = fun w => (1-(t-(⌊t⌋₊:ℝ)))*envelopeValue S c ⌊t⌋₊ w+
        (t-(⌊t⌋₊:ℝ))*envelopeValue S c (⌊t⌋₊+1) w := by
        funext w
        exact arcH_linear n ⌊t⌋₊ hh.1 (U w) t hh.2.1.le hh.2.2.le
      rw [hH,hv_eq t ht ht',hv_eq t ht ht',hv_eq t ht ht']
      dsimp [α]
      convert hq using 1 <;> ring
  }
  refine ⟨P,?_⟩
  change (n:ℝ)+((n:ℝ)+(⌊(n:ℝ)⌋₊:ℝ))+(⌊(n:ℝ)⌋₊:ℝ) ≤ _
  rw [Nat.floor_natCast]
  linarith

#print axioms nativeFeasible_to_controlled_paths
end
end O35Formal
open Set
namespace O35Formal
noncomputable section

/-- Public geometric acquisition certificate at length L. The gauge is common
to all finite sets of complete persistent legal native worlds. -/
def NativePriceBound (lam δ ζ : ℝ) (u : Utility) (K : Set Model) (ε L : ℝ) : Prop :=
  ∃ c : NativeLabel → ℝ, (∀ q, 0 ≤ c q) ∧ c none=0 ∧
    (∀ q,q ≠ none → 0 < c q) ∧ (∀ R : ℝ, {q | c q ≤ R}.Finite) ∧
    ∀ S : Finset (World lam δ ζ u K), ∃ P : NativeControlledPath S c ε, P.clock P.T ≤ L

theorem nativePriceBound_mono (lam δ ζ : ℝ) (u : Utility) (K : Set Model) (ε : ℝ)
    {L M : ℝ} (hLM : L ≤ M) :
    NativePriceBound lam δ ζ u K ε L → NativePriceBound lam δ ζ u K ε M := by
  rintro ⟨c,hc,hi,hpos,hco,h⟩
  refine ⟨c,hc,hi,hpos,hco,?_⟩
  intro S
  obtain ⟨P,hP⟩ := h S
  exact ⟨P,hP.trans hLM⟩

theorem nativePriceBound_nonneg (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (ε L : ℝ) (h : NativePriceBound lam δ ζ u K ε L) : 0 ≤ L := by
  obtain ⟨c,hc,hi,hpos,hco,h⟩ := h
  obtain ⟨P,hP⟩ := h ∅
  have ht : P.T ∈ Icc 0 P.T := ⟨P.T_nonneg,le_rfl⟩
  unfold NativeControlledPath.clock at hP
  linarith [P.T_nonneg,P.A_nonneg P.T ht,P.V_nonneg P.T ht]

theorem native_price_converse (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (hf : nativeFeasible lam δ ζ u K ε n) :
    NativePriceBound lam δ ζ u K ε (4*n) :=
  nativeFeasible_to_controlled_paths lam δ ζ u K hlam hz ε n hf

theorem native_price_achievability (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε L : ℝ)
    (h : NativePriceBound lam δ ζ u K ε L) :
    nativeFeasible lam δ ζ u K ε ⌈2*L⌉₊ := by
  obtain ⟨c,hc,hi,hpos,hco,h⟩ := h
  apply controlled_paths_to_native_feasible lam δ ζ u K hlam hz ε _ c hc hi hco
  intro S
  obtain ⟨P,hP⟩ := h S
  refine ⟨P,?_⟩
  have hh := Nat.le_ceil (2*L)
  linarith

def nativeAcquisitionPrice (lam δ ζ : ℝ) (u : Utility) (K : Set Model) (ε : ℝ) : ℝ :=
  sInf {L | NativePriceBound lam δ ζ u K ε L}

theorem native_price_le_four_reads (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (hf : nativeFeasible lam δ ζ u K ε n) :
    nativeAcquisitionPrice lam δ ζ u K ε ≤ 4*n := by
  apply csInf_le
  · exact ⟨0,fun L hL => nativePriceBound_nonneg lam δ ζ u K ε L hL⟩
  · exact native_price_converse lam δ ζ u K hlam hz ε n hf

theorem native_price_cap (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ)
    (hfin : ∃ L, NativePriceBound lam δ ζ u K ε L) :
    nativeFeasible lam δ ζ u K ε (⌈2*nativeAcquisitionPrice lam δ ζ u K ε⌉₊+1) := by
  have hne : ({L | NativePriceBound lam δ ζ u K ε L} : Set ℝ).Nonempty := hfin
  have hnear : nativeAcquisitionPrice lam δ ζ u K ε < nativeAcquisitionPrice lam δ ζ u K ε+1/4 := by linarith
  obtain ⟨L,hL,hlt⟩ := exists_lt_of_csInf_lt hne hnear
  obtain ⟨c,hc,hi,hpos,hco,h⟩ := hL
  apply controlled_paths_to_native_feasible lam δ ζ u K hlam hz ε _ c hc hi hco
  intro S
  obtain ⟨P,hP⟩ := h S
  refine ⟨P,?_⟩
  have hh := Nat.le_ceil (2*nativeAcquisitionPrice lam δ ζ u K ε)
  push_cast
  linarith

/-- Exact-target admission and unrestricted converse, expressed by one
public local acquisition price for all original native legal worlds. -/
theorem native_matching_acquisition (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ)
    (hfin : ∃ L, NativePriceBound lam δ ζ u K ε L) :
    (∀ n : ℕ, nativeFeasible lam δ ζ u K ε n →
      nativeAcquisitionPrice lam δ ζ u K ε ≤ 4*n) ∧
    nativeFeasible lam δ ζ u K ε (⌈2*nativeAcquisitionPrice lam δ ζ u K ε⌉₊+1) :=
  ⟨fun n hn => native_price_le_four_reads lam δ ζ u K hlam hz ε n hn,
    native_price_cap lam δ ζ u K hlam hz ε hfin⟩

theorem native_finite_price_iff (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) :
    (∃ n, nativeFeasible lam δ ζ u K ε n) ↔ ∃ L, NativePriceBound lam δ ζ u K ε L := by
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨4*n,native_price_converse lam δ ζ u K hlam hz ε n hn⟩
  · rintro ⟨L,hL⟩
    exact ⟨_,native_price_achievability lam δ ζ u K hlam hz ε L hL⟩

#print axioms native_finite_price_iff
#print axioms nativePriceBound_mono
#print axioms nativePriceBound_nonneg
#print axioms native_price_converse
#print axioms native_price_achievability
#print axioms native_price_le_four_reads
#print axioms native_price_cap
#print axioms native_matching_acquisition
end
end O35Formal
