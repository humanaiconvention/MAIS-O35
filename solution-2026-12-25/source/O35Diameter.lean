import O35Main
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem O34Local_restrict (lam : ℝ) (u : Utility) (K K' : Set Model) (L δ0 : ℝ)
    (hsub : K'⊆K) (hO : O34Local lam u K L δ0) : O34Local lam u K' L δ0 := by
  intro δ hδ hδ0 p m hm m' hm'
  apply hO δ hδ hδ0 p m ⟨hsub hm.1,hm.2⟩ m' ⟨hsub hm'.1,hm'.2⟩

def nativeDiameterSet (lam : ℝ) (K : Set Model) : Set ℝ :=
  {0} ∪ {D | ∃ m m' : Model,m∈K ∧ admissible lam m ∧ m'∈K ∧ admissible lam m' ∧
    D=nativeModelDistance m m'}

def nativeDiameter (lam : ℝ) (K : Set Model) : ℝ := sSup (nativeDiameterSet lam K)

theorem nativeDiameter_bounds (lam : ℝ) (K : Set Model) (hlam : 0 ≤ lam) :
    0 ≤ nativeDiameter lam K ∧ nativeDiameter lam K ≤ 1 := by
  have hB : BddAbove (nativeDiameterSet lam K) := by
    refine ⟨1,?_⟩
    rintro x (hx|hx)
    · rw [show x=0 from hx]; norm_num
    · obtain ⟨m,m',hm,ha,hm',ha',rfl⟩ := hx
      exact (nativeModelDistance_bounds hlam m m' ha ha').2
  have hN : (nativeDiameterSet lam K).Nonempty := ⟨0,Or.inl rfl⟩
  refine ⟨le_csSup hB (Or.inl rfl),csSup_le hN ?_⟩
  intro x hx
  rcases hx with hx|hx
  · rw [show x=0 from hx]; norm_num
  · obtain ⟨m,m',hm,ha,hm',ha',rfl⟩ := hx
    exact (nativeModelDistance_bounds hlam m m' ha ha').2

/-- Any nontrivial original locus has a public pair witnessing at least
half its physical diameter, enough for the sharp asymptotic reliability
term. Empty/singleton effective loci are the zero-read case. -/
theorem nativeDiameter_witness (lam : ℝ) (K : Set Model) (hlam : 0 ≤ lam) :
    0 < nativeDiameter lam K →
      ∃ m m' : Model,(m∈K ∧ admissible lam m) ∧ (m'∈K ∧ admissible lam m') ∧
        nativeDiameter lam K/2 ≤ nativeModelDistance m m' := by
  intro hD
  have hn : (nativeDiameterSet lam K).Nonempty := ⟨0,Or.inl rfl⟩
  have hlt : nativeDiameter lam K/2 < nativeDiameter lam K := by linarith
  obtain ⟨r,hr,h⟩ := exists_lt_of_lt_csSup hn hlt
  rcases hr with hr|hr
  · rw [show r=0 from hr] at h; linarith
  · obtain ⟨m,m',hm,ha,hm',ha',rfl⟩ := hr
    exact ⟨m,m',⟨hm,ha⟩,⟨hm',ha'⟩,h.le⟩

theorem nativeDiameter_zero (lam δ ζ : ℝ) (u : Utility) (K : Set Model) (hlam : 0 ≤ lam)
    (hn : ∃ m∈K,admissible lam m) (hD : nativeDiameter lam K=0) :
    nativeFeasible lam δ ζ u K 0 0 := by
  obtain ⟨m,hm,ha⟩ := hn
  apply native_degenerate_locus_zero lam δ ζ u K hlam m ⟨hm,ha⟩
  intro m' hm' ha'
  have hB : BddAbove (nativeDiameterSet lam K) := by
    refine ⟨1,?_⟩
    rintro x (hx|hx)
    · rw [show x=0 from hx]; norm_num
    · obtain ⟨v,v',hv,hva,hv',hva',rfl⟩ := hx
      exact (nativeModelDistance_bounds hlam v v' hva hva').2
  have h := le_csSup hB (show nativeModelDistance m' m∈nativeDiameterSet lam K from Or.inr ⟨m',m,hm',ha',hm,ha,rfl⟩)
  change nativeModelDistance m' m ≤ nativeDiameter lam K at h
  rw [hD] at h
  exact le_antisymm h (nativeModelDistance_bounds hlam m' m ha' ha).1

/-- Matching explicit outer rate stated using the physical diameter itself,
rather than a supplied pair witness. The constants are independent of
tolerance, regret and flip noise. -/
theorem native_outer_diameter_matching (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (L δ0 ε : ℝ) (hlam : 0<lam) (hu : utilityAdmissible lam u) (hδ : 0≤δ)
    (hz : 0≤ζ ∧ ζ<1/2) (hL : 0≤L) (hδ0 : 0<δ0)
    (hO34 : O34Local lam u K L δ0)
    (hD : 0<nativeDiameter lam K) (he : 0<ε ∧ ε≤nativeDiameter lam K/32)
    (hreg : δ≤(lam/(1+lam))*(ε/outerScale L δ0)/48) :
    (∃ n : ℕ,nativeFeasible lam δ ζ u K ε n ∧
      (n:ℝ)≤outerMatchingConstant L δ0 (nativeDiameter lam K/2)*
        nativeOuterRate lam K ζ (nativeDiameter lam K) ε) ∧
    (∀ n : ℕ,nativeFeasible lam δ ζ u K ε n →
      nativeOuterRate lam K ζ (nativeDiameter lam K) ε≤200*(n:ℝ)) := by
  let D := nativeDiameter lam K
  have hDp : 0<D := hD
  have hD1 : D≤1 := (nativeDiameter_bounds lam K hlam.le).2
  obtain ⟨m,m',hm,hm',hsep⟩ := nativeDiameter_witness lam K hlam.le hD
  have hD2 : 0<D/2 := by linarith
  have he' : 0<ε ∧ ε≤(D/2)/16 := ⟨he.1,by linarith [he.2]⟩
  have hmono : nativeOuterRate lam K ζ (D/2) ε≤nativeOuterRate lam K ζ D ε := by
    unfold nativeOuterRate
    by_cases hζ : ζ=0
    · simp [hζ]
    · rw [if_neg hζ,if_neg hζ]
      have hζp : 0<ζ := lt_of_le_of_ne hz.1 (Ne.symm hζ)
      have htest := (testNats_bounds ζ ⟨hζp,hz.2⟩).1
      have hd : 0<(1-2*ζ)^2 := sq_pos_of_ne_zero (by linarith [hz.2])
      have hct : 0<testNats ζ := by linarith
      have hlog := Real.log_le_log (div_pos hD2 he.1) ((div_le_div_iff_of_pos_right he.1).2 (show D/2≤D by linarith))
      exact add_le_add_right (div_le_div_of_nonneg_right hlog hct.le) _
  have hconstant : 0≤outerMatchingConstant L δ0 (D/2) := by
    unfold outerMatchingConstant
    have hA : 1≤outerScale L δ0 := by
      unfold outerScale
      have hC : 0≤max (L/4) (1/(4*δ0)) := le_trans (by positivity : 0≤L/4) (le_max_left _ _)
      linarith
    have hlog : 0≤Real.log (outerScale L δ0/(D/2)) := Real.log_nonneg ((le_div_iff₀ hD2).2 (by linarith))
    have hlog' : 0≤Real.log ((((⌈64*outerScale L δ0⌉₊+1)^3:ℕ):ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ((⌈64*outerScale L δ0⌉₊+1)^3:ℕ)])
    positivity
  have hrel : nativeOuterRate lam K ζ D ε≤2*nativeOuterRate lam K ζ (D/2) ε := by
    let P := nativePackingSize lam K (8*ε)
    have hcap := capNats_gap_comparison ζ hz
    have hcp : 0<capNats ζ := by
      have h := sq_pos_of_ne_zero (show 1-2*ζ≠0 by linarith [hz.2])
      linarith [hcap.1]
    have hlogP : 0≤Real.log ((P:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) P])
    unfold nativeOuterRate
    by_cases hζ : ζ=0
    · simp [hζ]
      change Real.log ((P:ℝ)+1)/capNats 0≤2*(Real.log ((P:ℝ)+1)/capNats 0)
      rw [hζ] at hcp
      linarith [div_nonneg hlogP hcp.le]
    · rw [if_neg hζ,if_neg hζ]
      have hζp : 0<ζ := lt_of_le_of_ne hz.1 (Ne.symm hζ)
      have htest := (testNats_bounds ζ ⟨hζp,hz.2⟩).1
      have hd : 0<(1-2*ζ)^2 := sq_pos_of_ne_zero (by linarith [hz.2])
      have hct : 0<testNats ζ := by linarith
      have hh : Real.log (D/ε)=Real.log ((D/2)/ε)+Real.log 2 := by
        rw [Real.log_div (ne_of_gt hDp) (ne_of_gt he.1),Real.log_div (ne_of_gt hD2) (ne_of_gt he.1),Real.log_div (ne_of_gt hDp) (by norm_num)]
        ring
      have hDε : 2≤(D/2)/ε := (le_div_iff₀ he.1).2 (by linarith [he.2])
      have hsmall := Real.log_le_log (by norm_num : (0:ℝ)<2) hDε
      have hrel' : Real.log (D/ε)/testNats ζ≤2*(Real.log ((D/2)/ε)/testNats ζ) := by
        rw [←mul_div_assoc]
        apply (div_le_div_iff_of_pos_right hct).2
        linarith
      change Real.log ((P:ℝ)+1)/capNats ζ+Real.log (D/ε)/testNats ζ≤_
      linarith [div_nonneg hlogP hcp.le]
  constructor
  · obtain ⟨n,hf,hn⟩ := native_outer_rate_upper lam δ ζ u K L δ0 (D/2) ε hlam hu hδ hz hL hδ0 hO34 hD2 he' m m' hm hm' hsep hreg
    exact ⟨n,hf,hn.trans (mul_le_mul_of_nonneg_left hmono hconstant)⟩
  · intro n hf
    have hl := native_outer_rate_lower lam δ ζ u K hlam.le hδ hz (D/2) ε hD2 he' m m' hm hm' hsep n hf
    linarith [hrel,hl]

#print axioms native_outer_diameter_matching
#print axioms O34Local_restrict
#print axioms nativeDiameter_bounds
#print axioms nativeDiameter_witness
#print axioms nativeDiameter_zero
end
end O35Formal

