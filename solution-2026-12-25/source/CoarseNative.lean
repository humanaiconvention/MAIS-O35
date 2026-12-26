import CoarseSearch
import WeightedProbe
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Public native rational threshold labels for a g-separated ordered coarse
cell. Endpoints get a genuine set-set constant sign query. No true cell
is passed to the chosen probe function. -/
theorem native_coarse_probes (lam δ ζ : ℝ) (u : Utility) (hu : utilityAdmissible lam u)
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (K : Set Model) (q : Query) (M : ℕ) (hM : 0 < M)
    (cut : ℕ → ℝ) (hcut : ∀ j, 0 < j → j < M → -1 ≤ cut j ∧ cut j ≤ 1)
    (g r : ℝ) (hg : 0 < g ∧ g ≤ 2)
    (hr : ζ+(1-2*ζ)*(δ/((lam/(1+lam))*g/2)) ≤ r) :
    ∃ probe : ℕ → NativeLabel, ∀ w : World lam δ ζ u K,∀ i < M,
      (∀ j,0 < j → j < M →
        (j ≤ i → g ≤ queryScore (gap u) w.truth q-cut j) ∧
        (i < j → g ≤ cut j-queryScore (gap u) w.truth q)) →
      ∀ j ≤ M,1-r ≤ bitMass (nativeLabelMean w (probe j)) (comparatorTruth i j) := by
  classical
  obtain ⟨raw,hraw⟩ := native_weighted_probe lam δ ζ u hu hlam hz K q (g/2) (by linarith [hg.1])
  obtain ⟨xp,yp,hp⟩ := hu.2.2.1
  obtain ⟨xn,yn,hn⟩ := hu.2.2.2.1
  have hp' := hu.2.1 xp yp
  rw [abs_of_pos hp] at hp'
  have hn' := hu.2.1 xn yn
  rw [abs_of_neg hn] at hn'
  let pos := pureQuery (setProfile xp) (setProfile yp)
  let neg := pureQuery (setProfile xn) (setProfile yn)
  let a0 := lam/(1+lam)
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have hsmall : a0*g/2 ≤ lam := by
    dsimp [a0]
    have hh : lam/(1+lam) ≤ lam := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hg.2 ha0.le]
  have hconst : ζ+(1-2*ζ)*(δ/lam) ≤ r := by
    have h := div_le_div_of_nonneg_left hδ (div_pos (mul_pos ha0 hg.1) (by norm_num)) hsmall
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-2*ζ by linarith [hz.2])
    linarith
  let probe := fun j => if j=0 then some pos else if M ≤ j then some neg else raw (cut j)
  refine ⟨probe,?_⟩
  intro w i hi hm j hj
  by_cases h0 : j=0
  · have hsign : lam ≤ queryScore (gap u) w.truth pos := by
      dsimp [pos]
      rw [queryScore_pure,score_set_set]
      exact hp'
    have h := (native_anchor_response w hz pos lam hlam).1 hsign
    rw [mul_div_assoc] at h
    simp [probe,h0,comparatorTruth,bitMass,nativeLabelMean]
    linarith
  · by_cases hM' : M ≤ j
    · have hsign : queryScore (gap u) w.truth neg ≤ -lam := by
        dsimp [neg]
        rw [queryScore_pure,score_set_set]
        linarith
      have h := (native_anchor_response w hz neg lam hlam).2 hsign
      rw [mul_div_assoc] at h
      have hi' : ¬j ≤ i := by omega
      simp [probe,h0,hM',comparatorTruth,hi',bitMass,nativeLabelMean]
      linarith
    · have hj1 : 0 < j := Nat.pos_of_ne_zero h0
      have hj2 : j < M := Nat.lt_of_not_ge hM'
      have h := hraw w (cut j) (hcut j hj1 hj2)
      let s := queryScore (gap u) w.truth q
      have hds (d : ℝ) (hd : g ≤ d) : ζ+(1-2*ζ)*(δ/(a0*d/2)) ≤ r := by
        have h := div_le_div_of_nonneg_left hδ (div_pos (mul_pos ha0 hg.1) (by norm_num)) (show a0*g/2 ≤ a0*d/2 by nlinarith)
        have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-2*ζ by linarith [hz.2])
        linarith
      by_cases hij : j ≤ i
      · have hd := (hm j hj1 hj2).1 hij
        change g ≤ s-cut j at hd
        have hh := h.1 (show 2*(g/2) ≤ s-cut j by linarith)
        change 1-nativeLabelMean w (raw (cut j)) ≤ ζ+(1-2*ζ)*(δ/(a0*(s-cut j)/2)) at hh
        have h3 := hh.trans (hds (s-cut j) hd)
        simp [probe,h0,hM',comparatorTruth,hij,bitMass]
        linarith
      · have hd := (hm j hj1 hj2).2 (Nat.lt_of_not_ge hij)
        change g ≤ cut j-s at hd
        have hh := h.2 (show 2*(g/2) ≤ cut j-s by linarith)
        change nativeLabelMean w (raw (cut j)) ≤ ζ+(1-2*ζ)*(δ/(a0*(cut j-s)/2)) at hh
        have h3 := hh.trans (hds (cut j-s) hd)
        simp [probe,h0,hM',comparatorTruth,hij,bitMass]
        linarith

theorem native_coarse_cell_policy (lam δ ζ : ℝ) (u : Utility) (hu : utilityAdmissible lam u)
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (K : Set Model) (q : Query) (M : ℕ) (hM : 0 < M)
    (cut : ℕ → ℝ) (hcut : ∀ j,0 < j → j < M → -1 ≤ cut j ∧ cut j ≤ 1)
    (g r : ℝ) (hg : 0 < g ∧ g ≤ 2) (hr : 0 < r ∧ r ≤ 1/2)
    (hrbound : ζ+(1-2*ζ)*(δ/((lam/(1+lam))*g/2)) ≤ r)
    (m l T : ℕ) (hl : 5 ≤ l) (hcap : 2*(2*Real.sqrt (r*(1-r)))^m ≤ (3/16:ℝ)^l) :
    ∃ tree : FullTree NativeLabel ℕ (m*(2*T)),∀ w : World lam δ ζ u K,∀ i < M,
      (∀ j,0 < j → j < M →
        (j ≤ i → g ≤ queryScore (gap u) w.truth q-cut j) ∧
        (i < j → g ≤ cut j-queryScore (gap u) w.truth q)) →
      fullRisk (nativeLabelMean w) (fun y => if y=i then (0:ℝ) else 1) (m*(2*T)) tree
         ≤  ((7/8:ℝ)^T*((M:ℝ)-1))^l := by
  obtain ⟨probe,hprobe⟩ := native_coarse_probes lam δ ζ u hu hlam hδ hz K q M hM cut hcut g r hg hrbound
  obtain ⟨tree,htree⟩ := native_ordered_coarse_policy lam δ ζ u K hz probe M hM r hr m l T hl hcap
  exact ⟨tree,fun w i hi h => htree w i hi (hprobe w i hi h)⟩

#print axioms native_coarse_probes
#print axioms native_coarse_cell_policy
end
end O35Formal

