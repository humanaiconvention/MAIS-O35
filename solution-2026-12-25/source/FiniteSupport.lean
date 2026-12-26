import GridLP
open Set Finset MeasureTheory
open scoped NNReal ENNReal
namespace O35Formal
noncomputable section

theorem native_finite_grid_sandwich_same_law (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (hu : utilityAdmissible lam u) (h η : ℝ) (hh : 0 < h) (hη : 0 < η)
    (k : ℕ) (hk : 0 < k) :
    ∃ S : Finset NativeLabel,∃ G : Finset (World lam δ ζ u K),
      ∀ ε : ℝ,∀ n : ℕ,
        (nativeFeasible lam δ ζ u K ε n → gridFeasible S G (ε+n*((1-2*ζ)*(h/δ))) n) ∧
        (∀ μ : NativePolicy n,(∀ᵐ t ∂(μ : Measure (NativePurePolicy n)), t ∈ treesWithin (↑S : Set NativeLabel) n) →
          (∀ w ∈ G,nativeExpectedRisk w n μ≤ε) →
          ∀ w : World lam δ ζ u K,nativeExpectedRisk w n μ≤ε+η+n*((1-2*ζ)*(4*η/δ+1/(k:ℝ)))) := by
  classical
  obtain ⟨Q,hQ⟩ := query_finite_net h hh
  have hsel : ∀ q : Query, ∃ q' : ↥Q,queryL1 q q'.val ≤ h := by
    intro q
    obtain ⟨q',hq',hd⟩ := hQ q
    exact ⟨⟨q',hq'⟩,hd⟩
  choose j0 hj0 using hsel
  let j := fun q : Query => if hq : q∈Q then (⟨q,hq⟩ : ↥Q) else j0 q
  have hj (q : Query) (hq : q∈Q) : j q=⟨q,hq⟩ := by simp [j,hq]
  have hjdist : ∀ q,queryL1 q (j q).val ≤ h := by
    intro q
    by_cases hq : q∈Q
    · rw [hj q hq]; simp [queryL1,hh.le]
    · simpa [j,hq] using hj0 q
  obtain ⟨T,hT⟩ := truth_finite_net lam K hlam η hη
  let S : Finset NativeLabel := insert none (Q.image some)
  let J := fun q : NativeLabel => q.map (fun q' => (j q').val)
  have hJS : ∀ q,J q ∈ S := by
    intro q
    cases q with
    | none => simp [J,S]
    | some q => exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(j q).val,(j q).property,rfl⟩)
  let G : Finset (World lam δ ζ u K) := Finset.univ.image
    (fun x : ↥T × (↥Q → Fin (k+1)) => completeGridWorld hδ.le j x.1.val k x.2)
  have hpos : 0 ≤ 1-2*ζ := by linarith [hz.2]
  have hlow : ∀ w ∈ G,∀ q,|nativeLabelMean w (J q)-nativeLabelMean w q|≤(1-2*ζ)*(h/δ) := by
    intro w hw q
    obtain ⟨⟨m,r⟩,_,rfl⟩ := Finset.mem_image.1 hw
    cases q with
    | none => simp [J,nativeLabelMean]; positivity
    | some q =>
      have hscore (q : Query) := (queryScore_query_lipschitz (gap u) m.val.val q (j q).val
        (admissible_truth lam m.val.val hlam m.val.property.2) (utility_gap_bounds lam u hu)).trans (hjdist q)
      have hg := completeGridWorld_query_gap (ζ:=ζ) hδ hz.2 j hj m.val k r h hscore q
      change |(completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m.val k r).observed (j q).val-
        (completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m.val k r).observed q| ≤ _
      rwa [abs_sub_comm]
  have hcover : ∀ w : World lam δ ζ u K,∃ w' ∈ G,w.truth.graph=w'.truth.graph ∧
      (∀ i,|w.truth.theta i-w'.truth.theta i|≤η) ∧
      ∀ q ∈ S,|nativeLabelMean w q-nativeLabelMean w' q|≤(1-2*ζ)*(4*η/δ+1/(k:ℝ)) := by
    intro w
    let m : GoodTruth lam K := ⟨w.truth,w.in_locus,w.margin⟩
    obtain ⟨m',hm',hg,hd⟩ := hT m
    obtain ⟨r,hr⟩ := completeGridWorld_cover hlam hδ hz.2 hu j hj m' k hk w η hη.le hg hd
    let w' := completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m' k r
    refine ⟨w',Finset.mem_image.2 ⟨(⟨m',hm'⟩,r),mem_univ _,rfl⟩,hg,hd,?_⟩
    intro q hq
    cases q with
    | none => simp [nativeLabelMean]; positivity
    | some q =>
      have hqQ : q ∈ Q := by simpa [S] using hq
      exact hr ⟨q,hqQ⟩
  refine ⟨S,G,fun ε n => ⟨?_,?_⟩⟩
  · exact native_grid_lower hlam hz S G J hJS _ (by positivity) hlow ε n
  · intro μ hwithin hμ w
    obtain ⟨w',hw',hg,htheta,hp⟩ := hcover w
    have h := native_grid_risk_transfer hlam hz S w w' η _ hη.le (by positivity) hg htheta hp n μ hwithin
    linarith [hμ w' hw']

theorem native_finite_grid_accuracy_same_law (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (hu : utilityAdmissible lam u) (n : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ S : Finset NativeLabel,∃ G : Finset (World lam δ ζ u K),
      ∀ ε : ℝ,
        (nativeFeasible lam δ ζ u K ε n → gridFeasible S G (ε+s) n) ∧
        (∀ μ : NativePolicy n,(∀ᵐ t ∂(μ : Measure (NativePurePolicy n)), t ∈ treesWithin (↑S : Set NativeLabel) n) →
          (∀ w ∈ G,nativeExpectedRisk w n μ≤ε) → ∀ w : World lam δ ζ u K,nativeExpectedRisk w n μ≤ε+s) := by
  let h := s*δ/(4*((n:ℝ)+1))
  let η := min (s/4) (s*δ/(16*((n:ℝ)+1)))
  have hh : 0 < h := by dsimp [h]; positivity
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (4*((n:ℝ)+1)/s)
  have hk' : 0 < (k:ℝ) := (by positivity : 0 < 4*((n:ℝ)+1)/s).trans hk
  have hkNat : 0 < k := by exact_mod_cast hk'
  obtain ⟨S,G,hG⟩ := native_finite_grid_sandwich_same_law lam δ ζ u K hlam hδ hz hu h η hh hη k hkNat
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hzpos : 0 ≤ 1-2*ζ := by linarith [hz.2]
  have hzle : 1-2*ζ ≤ 1 := by linarith [hz.1]
  have hbound : (n:ℝ)*(h/δ) ≤ s/4 := by
    have he : h/δ=s/(4*((n:ℝ)+1)) := by dsimp [h]; field_simp
    rw [he]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<4*((n:ℝ)+1))).2
    nlinarith
  have heta : (n:ℝ)*(4*η/δ) ≤ s/4 := by
    have he : η ≤ s*δ/(16*((n:ℝ)+1)) := min_le_right _ _
    have hm := (le_div_iff₀ (by positivity : 0<16*((n:ℝ)+1))).1 he
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hδ).2
    nlinarith [mul_nonneg (show 0 ≤ η from hη.le) (show 0 ≤ (n:ℝ) by positivity)]
  have hkbound : (n:ℝ)*(1/(k:ℝ)) ≤ s/4 := by
    have h := (div_lt_iff₀ hs).1 hk
    rw [← mul_div_assoc,mul_one]
    apply (div_le_iff₀ hk').2
    linarith
  have hlow : (n:ℝ)*((1-2*ζ)*(h/δ)) ≤ s := by
    have h' := mul_le_mul_of_nonneg_right hzle (show 0≤h/δ by positivity)
    have h'' := mul_le_mul_of_nonneg_left h' hn
    linarith
  have hupp : η+(n:ℝ)*((1-2*ζ)*(4*η/δ+1/(k:ℝ)))≤s := by
    have h' := mul_le_mul_of_nonneg_right hzle (show 0≤4*η/δ+1/(k:ℝ) by positivity)
    have h'' := mul_le_mul_of_nonneg_left h' hn
    have hη0 : η≤s/4 := min_le_left _ _
    nlinarith
  refine ⟨S,G,fun ε => ⟨?_,?_⟩⟩
  · intro hf
    obtain ⟨μ,hm,hμ⟩ := (hG ε n).1 hf
    exact ⟨μ,hm,fun w hw => by linarith [hμ w hw]⟩
  · intro μ hwithin hμ w
    have h := (hG ε n).2 μ hwithin hμ w
    linarith

/-- For positive regret, every feasible policy has a genuinely finite
support approximation with uniform risk error at the same cap. This is
not merely a finite-bank numerical estimate. -/
theorem native_finite_support_approx (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0≤lam) (hδ : 0<δ) (hz : 0≤ζ ∧ ζ<1/2) (hu : utilityAdmissible lam u)
    (n : ℕ) (ε s : ℝ) (hs : 0<s) (hf : nativeFeasible lam δ ζ u K ε n) :
    ∃ A : Finset (NativePurePolicy n),∃ a : NativePurePolicy n→ℝ,
      (∀ t∈A,0≤a t) ∧ (∑ t∈A,a t)=1 ∧
      ∀ w : World lam δ ζ u K,(∑ t∈A,a t*nativeFullRisk w n t)≤ε+s := by
  classical
  obtain ⟨S,G,hG⟩ := native_finite_grid_accuracy_same_law lam δ ζ u K hlam hδ hz hu n (s/4) (by positivity)
  obtain ⟨R,hR⟩ := finite_report_net (s/4) (by positivity)
  obtain ⟨A,hA,a,ha,hsum,hRisk⟩ := gridLP_complete_approx hlam hz S G (s/4) (by positivity) R hR
    (ε+s/4) n ((hG ε).1 hf)
  let μ := finiteLaw A a ha hsum
  have hwithin : ∀ᵐ t ∂(μ : Measure (NativePurePolicy n)),t∈treesWithin (↑S : Set NativeLabel) n := by
    rw [ae_iff]
    have hmeas : MeasurableSet {t : NativePurePolicy n | ¬t ∈ treesWithin (↑S : Set NativeLabel) n} :=
      (treesWithin_compact (Q:=NativeLabel) (Y:=NativeReportSpace) (↑S) S.finite_toSet.isCompact n).isClosed.measurableSet.compl
    change (∑ t ∈ A, ENNReal.ofReal (a t) • Measure.dirac t) {t | ¬t ∈ treesWithin (↑S : Set NativeLabel) n}=0
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Measure.smul_apply,Measure.dirac_apply' _ hmeas]
    have h := gridTreeSet_within S R n (hA t ht)
    simp [h]
  have hμ : ∀ w∈G,nativeExpectedRisk w n μ≤ε+s/4+2*(s/4) := by
    intro w hw
    unfold nativeExpectedRisk μ
    rw [finiteLaw_integral A a _ ha hsum]
    exact hRisk w hw
  have hfull := (hG (ε+s/4+2*(s/4))).2 μ hwithin hμ
  refine ⟨A,a,ha,hsum,?_⟩
  intro w
  have h := hfull w
  unfold nativeExpectedRisk μ at h
  rw [finiteLaw_integral A a _ ha hsum] at h
  linarith

#print axioms native_finite_grid_sandwich_same_law
#print axioms native_finite_grid_accuracy_same_law
#print axioms native_finite_support_approx
end
end O35Formal

