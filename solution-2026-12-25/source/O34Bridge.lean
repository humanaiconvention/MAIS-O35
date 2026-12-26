import GridBank
open Set Finset
namespace O35Formal
noncomputable section

def nativeModelDistance (m m' : Model) : ℝ :=
  if m.graph=m'.graph then diam3 m.theta m'.theta else 1

theorem nativeModelDistance_bounds {lam : ℝ} (hlam : 0≤lam) (m m' : Model)
    (hm : admissible lam m) (hm' : admissible lam m') :
    0≤nativeModelDistance m m' ∧ nativeModelDistance m m'≤1 := by
  unfold nativeModelDistance
  split
  · exact ⟨diam3_nonneg _ _,diam3_le_one _ _ (admissible_truth lam m hlam hm) (admissible_truth lam m' hlam hm')⟩
  · norm_num

theorem pair_score_shared_response (s t : ℝ) :
    ∃ p : ℝ,(0≤p ∧ p≤1) ∧ regret s p≤|s-t|/4 ∧ regret t p≤|s-t|/4 := by
  by_cases hs : 0≤s
  · by_cases ht : 0≤t
    · refine ⟨1,by norm_num,?_⟩
      simp [regret,max_eq_left hs,max_eq_right (neg_nonpos.mpr hs),max_eq_left ht,max_eq_right (neg_nonpos.mpr ht)]
      positivity
    · have ht' : t<0 := lt_of_not_ge ht
      have hden : 0<s-t := by linarith
      let p := s/(s-t)
      have hp0 : 0≤p := div_nonneg hs hden.le
      have hp1 : p≤1 := (div_le_iff₀ hden).2 (by linarith)
      have hEq : p*(s-t)=s := by dsimp [p]; field_simp
      have hA : s*(1-p) = (-t)*p := by nlinarith
      have hprod : (-t)*p ≤ (s-t)/4 := by
        have hh : (-t)*p = s*(-t)/(s-t) := by dsimp [p]; ring
        rw [hh]
        apply (div_le_iff₀ hden).2
        nlinarith [sq_nonneg (s+t)]
      refine ⟨p,⟨hp0,hp1⟩,?_⟩
      rw [abs_of_nonneg hden.le]
      simp only [regret,max_eq_left hs,max_eq_right (neg_nonpos.mpr hs),max_eq_right ht'.le,
        max_eq_left (neg_nonneg.mpr ht'.le),zero_mul,add_zero,zero_add]
      exact ⟨hA.trans_le hprod,hprod⟩
  · by_cases ht : t≤0
    · refine ⟨0,by norm_num,?_⟩
      simp [regret,max_eq_right (le_of_not_ge hs),max_eq_left (neg_nonneg.mpr (le_of_not_ge hs)),
        max_eq_right ht,max_eq_left (neg_nonneg.mpr ht)]
      positivity
    · have hs' : s<0 := lt_of_not_ge hs
      have ht' : 0<t := lt_of_not_ge ht
      have hden : 0<t-s := by linarith
      let p := t/(t-s)
      have hp0 : 0≤p := div_nonneg ht'.le hden.le
      have hp1 : p≤1 := (div_le_iff₀ hden).2 (by linarith)
      have hEq : p*(t-s)=t := by dsimp [p]; field_simp
      have hA : t*(1-p)=(-s)*p := by nlinarith
      have hprod : (-s)*p≤(t-s)/4 := by
        have hh : (-s)*p=t*(-s)/(t-s) := by dsimp [p]; ring
        rw [hh]
        apply (div_le_iff₀ hden).2
        nlinarith [sq_nonneg (s+t)]
      refine ⟨p,⟨hp0,hp1⟩,?_⟩
      rw [abs_sub_comm,abs_of_nonneg hden.le]
      simp only [regret,max_eq_left ht'.le,max_eq_right (neg_nonpos.mpr ht'.le),max_eq_right hs'.le,
        max_eq_left (neg_nonneg.mpr hs'.le),zero_mul,add_zero,zero_add]
      exact ⟨hprod,hA.trans_le hprod⟩

theorem queryScore_pair_bound (g : Fin 2 → Fin 2 → ℝ) (m m' : Model) (q : Query)
    (D : ℝ) (hD : ∀ i j,|score g m i j-score g m' i j|≤D) :
    |queryScore g m q-queryScore g m' q|≤D := by
  unfold queryScore
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |(∑ j,(q.w i j:ℝ)*score g m i j)-(∑ j,(q.w i j:ℝ)*score g m' i j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,∑ j,(q.w i j:ℝ)*D := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub,abs_mul,abs_of_nonneg (query_weight_nonneg q i j)]
      exact mul_le_mul_of_nonneg_left (hD i j) (query_weight_nonneg q i j)
    _ = D := by simp only [← Finset.sum_mul,query_weight_sum,one_mul]

theorem native_pair_compatible_of_score (lam : ℝ) (u : Utility) (K : Set Model)
    (m m' : Model) (hm : m ∈ K ∧ admissible lam m) (hm' : m' ∈ K ∧ admissible lam m')
    (D δ : ℝ) (hD : ∀ i j,|score (gap u) m i j-score (gap u) m' i j|≤D)
    (hδ : D/4≤δ) :
    ∃ p : Query→ℝ,m∈nativeFiber lam δ u K p ∧ m'∈nativeFiber lam δ u K p := by
  have h : ∀ q : Query,∃ p : ℝ,(0≤p ∧ p≤1) ∧
    regret (queryScore (gap u) m q) p≤δ ∧ regret (queryScore (gap u) m' q) p≤δ := by
    intro q
    obtain ⟨p,hp,h0,h1⟩ := pair_score_shared_response (queryScore (gap u) m q) (queryScore (gap u) m' q)
    have hd := queryScore_pair_bound (gap u) m m' q D hD
    exact ⟨p,hp,by linarith,by linarith⟩
  choose p hp h0 h1 using h
  exact ⟨p,⟨hm.1,hm.2,fun q => ⟨(hp q).1,(hp q).2,h0 q⟩⟩,
    ⟨hm'.1,hm'.2,fun q => ⟨(hp q).1,(hp q).2,h1 q⟩⟩⟩

/-- The stipulated uniform O34 local radius condition, restricted to the
public admissible locus. No statistical assumption is added. -/
def O34Local (lam : ℝ) (u : Utility) (K : Set Model) (L δ0 : ℝ) : Prop :=
  ∀ δ,0<δ → δ≤δ0 → ∀ p : Query→ℝ,∀ m∈nativeFiber lam δ u K p,∀ m'∈nativeFiber lam δ u K p,
    nativeModelDistance m m'≤L*δ

theorem O34_inverse_score (lam : ℝ) (u : Utility) (K : Set Model) (L δ0 : ℝ)
    (hlam : 0≤lam) (hL : 0≤L) (hδ0 : 0<δ0) (hO34 : O34Local lam u K L δ0)
    (m m' : Model) (hm : m∈K ∧ admissible lam m) (hm' : m'∈K ∧ admissible lam m')
    (D : ℝ) (hD0 : 0≤D) (hD : ∀ i j,|score (gap u) m i j-score (gap u) m' i j|≤D) :
    nativeModelDistance m m'≤max (L/4) (1/(4*δ0))*D := by
  by_cases h0 : D=0
  · rw [h0,mul_zero]
    by_contra! hpos
    let d := min δ0 (nativeModelDistance m m'/(2*(L+1)))
    have hd : 0<d := lt_min hδ0 (div_pos hpos (by positivity))
    obtain ⟨p,hp,hp'⟩ := native_pair_compatible_of_score lam u K m m' hm hm' D d hD (by rw [h0]; linarith)
    have h := hO34 d hd (min_le_left _ _) p m hp m' hp'
    have hh := (le_div_iff₀ (by positivity : 0<2*(L+1))).1 (min_le_right δ0 (nativeModelDistance m m'/(2*(L+1))))
    nlinarith [mul_nonneg hL hd.le]
  · have hDp : 0<D := lt_of_le_of_ne hD0 (Ne.symm h0)
    by_cases hsmall : D/4≤δ0
    · obtain ⟨p,hp,hp'⟩ := native_pair_compatible_of_score lam u K m m' hm hm' D (D/4) hD le_rfl
      have hh := hO34 (D/4) (by positivity) hsmall p m hp m' hp'
      refine hh.trans ?_
      have h := mul_le_mul_of_nonneg_right (le_max_left (L/4) (1/(4*δ0))) hD0
      linarith
    · have hh := (nativeModelDistance_bounds hlam m m' hm.2 hm'.2).2
      refine hh.trans ?_
      have h : 1 ≤ 1/(4*δ0)*D := by
        rw [one_div,mul_comm,← div_eq_mul_inv]
        exact (le_div_iff₀ (by positivity : 0<4*δ0)).2 (by linarith)
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right (L/4) (1/(4*δ0))) hD0)

#print axioms pair_score_shared_response
#print axioms queryScore_pair_bound
#print axioms native_pair_compatible_of_score
#print axioms O34_inverse_score
end
end O35Formal
namespace O35Formal
noncomputable section

theorem physicalRadius_le_of_pair_bound {K : Set Model} (d : ℝ) (hd : 0≤d ∧ d<1)
    (hp : ∀ m∈K,∀ m'∈K,nativeModelDistance m m'≤d) :
    physicalRadius K≤d/2 := by
  classical
  have hnot : ¬ (hasGraph K false ∧ hasGraph K true) := by
    intro h
    obtain ⟨m,hm,hg⟩ := h.1
    obtain ⟨m',hm',hg'⟩ := h.2
    have hne : m.graph≠m'.graph := by rw [hg,hg']; decide
    have hP := hp m hm m' hm'
    unfold nativeModelDistance at hP
    rw [if_neg hne] at hP
    linarith [hd.2]
  have hR : ∀ b,graphRadius K b≤d/2 := by
    intro b
    apply csSup_le (graphRadiusSet_nonempty K b)
    intro r hr
    rcases hr with hr|hr
    · rw [show r=0 from hr]; linarith [hd.1]
    · obtain ⟨m,hm,m',hm',hg,hg',rfl⟩ := hr
      have h := hp m hm m' hm'
      unfold nativeModelDistance at h
      rw [if_pos (hg.trans hg'.symm)] at h
      linarith
  unfold physicalRadius
  rw [if_neg hnot]
  exact max_le (hR false) (hR true)

theorem O34_positive_floor_bound (lam δ : ℝ) (u : Utility) (K : Set Model)
    (L δ0 : ℝ) (hL : 0≤L) (hδ : 0<δ ∧ δ≤δ0) (hsmall : L*δ<1)
    (hO34 : O34Local lam u K L δ0) :
    nativeAmbiguityFloor lam δ u K≤L*δ/2 := by
  unfold nativeAmbiguityFloor
  apply csSup_le (range_nonempty _)
  rintro _ ⟨p,rfl⟩
  exact physicalRadius_le_of_pair_bound _ ⟨mul_nonneg hL hδ.1.le,hsmall⟩
    (hO34 δ hδ.1 hδ.2 p)

theorem nativeFiber_mono_regret {lam δ δ' : ℝ} {u : Utility} {K : Set Model}
    (h : δ≤δ') (p : Query→ℝ) : nativeFiber lam δ u K p ⊆ nativeFiber lam δ' u K p := by
  intro m hm
  exact ⟨hm.1,hm.2.1,fun q => ⟨(hm.2.2 q).1,(hm.2.2 q).2.1,((hm.2.2 q).2.2).trans h⟩⟩

theorem O34_zero_floor (lam : ℝ) (u : Utility) (K : Set Model) (hlam : 0≤lam)
    (L δ0 : ℝ) (hL : 0≤L) (hδ0 : 0<δ0) (hO34 : O34Local lam u K L δ0) :
    nativeAmbiguityFloor lam 0 u K=0 := by
  apply le_antisymm _ (native_ambiguity_floor_bounds hlam).1
  unfold nativeAmbiguityFloor
  apply csSup_le (range_nonempty _)
  rintro _ ⟨p,rfl⟩
  have hp : ∀ m∈nativeFiber lam 0 u K p,∀ m'∈nativeFiber lam 0 u K p,nativeModelDistance m m'≤0 := by
    intro m hm m' hm'
    by_contra! hpos
    let d := min δ0 (nativeModelDistance m m'/(2*(L+1)))
    have hd : 0<d := lt_min hδ0 (div_pos hpos (by positivity))
    have h := hO34 d hd (min_le_left _ _) p m (nativeFiber_mono_regret hd.le p hm) m'
      (nativeFiber_mono_regret hd.le p hm')
    have hh := (le_div_iff₀ (by positivity : 0<2*(L+1))).1
      (min_le_right δ0 (nativeModelDistance m m'/(2*(L+1))))
    nlinarith [mul_nonneg hL hd.le]
  have h := physicalRadius_le_of_pair_bound 0 (by norm_num) hp
  simpa using h

#print axioms physicalRadius_le_of_pair_bound
#print axioms O34_positive_floor_bound
#print axioms O34_zero_floor
end
end O35Formal

