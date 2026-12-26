import GridBank
open Set Finset
namespace O35Formal
noncomputable section

def pureQuery (i j : Fin 4) : Query where
  w := fun r c => if r=i ∧ c=j then 1 else 0
  nonneg := by intros; split <;> norm_num
  sum_one := by
    simp [ite_and,Finset.sum_ite_irrel]

theorem queryScore_pure (g : Fin 2→Fin 2→ℝ) (m : Model) (i j : Fin 4) :
    queryScore g m (pureQuery i j)=score g m i j := by
  unfold queryScore pureQuery
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ h; simp [h]
    · simp
  · intro k _ h
    apply Finset.sum_eq_zero
    intro l _
    simp [h]
  · simp

def setProfile (b : Fin 2) : Fin 4 := if b=0 then 2 else 3

theorem score_set_set (g : Fin 2→Fin 2→ℝ) (m : Model) (x y : Fin 2) :
    score g m (setProfile x) (setProfile y)=g x y := by
  rcases m with ⟨graph,θ⟩
  cases graph <;> fin_cases x <;> fin_cases y <;>
    simp [score,setProfile,Op,bitMass,bitIndex,childParam,Fintype.sum_bool]

def mixQuery (q q' : Query) (r : ℚ) (hr : 0≤r ∧ r≤1) : Query where
  w := fun i j => r*q.w i j+(1-r)*q'.w i j
  nonneg := fun i j => add_nonneg (mul_nonneg hr.1 (q.nonneg i j))
    (mul_nonneg (sub_nonneg.mpr hr.2) (q'.nonneg i j))
  sum_one := by
    simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,q.sum_one,q'.sum_one]
    ring

theorem queryScore_mix (g : Fin 2→Fin 2→ℝ) (m : Model) (q q' : Query) (r : ℚ)
    (hr : 0≤r ∧ r≤1) :
    queryScore g m (mixQuery q q' r hr) =
      (r:ℝ)*queryScore g m q+(1-(r:ℝ))*queryScore g m q' := by
  unfold queryScore mixQuery
  push_cast
  simp only [add_mul,Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

theorem queryScore_bound (g : Fin 2→Fin 2→ℝ) (m : Model) (q : Query)
    (hm : physicalTruth m) (hg : ∀ x y,-1≤g x y ∧ g x y≤1) :
    |queryScore g m q|≤1 := by
  unfold queryScore
  calc
    _ ≤ ∑ i,|∑ j,(q.w i j:ℝ)*score g m i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,∑ j,(q.w i j:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (query_weight_nonneg q i j)]
      simpa using mul_le_mul_of_nonneg_left (abs_le.mpr (native_score_bounds g m i j hm hg)) (query_weight_nonneg q i j)
    _ = 1 := query_weight_sum q

/-- A native rational mixture approximates the real anchor cut uniformly,
without knowing the causal truth. -/
theorem native_anchor_cut (lam : ℝ) (u : Utility) (hu : utilityAdmissible lam u)
    (hlam : 0<lam) (q : Query) (c γ : ℝ) (hc : -1≤c ∧ c≤1) (hγ : 0<γ) :
    ∃ q' : Query,∃ a : ℝ, lam/(1+lam)≤a ∧
      ∀ m : Model,physicalTruth m →
        |queryScore (gap u) m q' - a*(queryScore (gap u) m q-c)|≤γ := by
  classical
  let g := gap u
  have hgb := utility_gap_bounds lam u hu
  have hanchor : ∃ x y, (0<c → g x y≤-lam) ∧ (c≤0 → lam≤g x y) := by
    by_cases hc0 : 0<c
    · obtain ⟨x,y,hn⟩ := hu.2.2.2.1
      refine ⟨x,y,?_,fun h => (not_lt_of_ge h hc0).elim⟩
      intro _
      have h := hu.2.1 x y
      rw [abs_of_neg hn] at h
      linarith
    · obtain ⟨x,y,hp⟩ := hu.2.2.1
      refine ⟨x,y,fun h => (hc0 h).elim,?_⟩
      intro _
      have h := hu.2.1 x y
      rwa [abs_of_pos hp] at h
  obtain ⟨x,y,hneg,hpos⟩ := hanchor
  let b := g x y
  let a := |b|/(|b|+|c|)
  have hb : lam≤|b| := hu.2.1 x y
  have hbpos : 0 < |b| := hlam.trans_le hb
  have hden : 0 < |b|+|c| := by linarith [abs_nonneg c]
  have ha0 : 0<a := div_pos hbpos hden
  have ha1 : a≤1 := (div_le_iff₀ hden).2 (by linarith [abs_nonneg c])
  have hal : lam/(1+lam)≤a := by
    unfold a
    apply (div_le_div_iff₀ (by positivity : 0<1+lam) hden).2
    -- after cross multiplication the inequality is lam*|c| ≤ |b|
    have hc1 : |c|≤1 := abs_le.mpr hc
    nlinarith [mul_le_mul_of_nonneg_left hc1 hlam.le]
  have hab : (1-a)*b= -a*c := by
    have haeq : a*(|b|+|c|)=|b| := by dsimp [a]; field_simp
    by_cases hc0 : 0<c
    · have hbn : b≤-lam := hneg hc0
      rw [abs_of_neg (by linarith : b<0),abs_of_pos hc0] at haeq
      nlinarith
    · have hbp : lam≤b := hpos (le_of_not_gt hc0)
      rw [abs_of_pos (by linarith : 0<b),abs_of_nonpos (le_of_not_gt hc0)] at haeq
      nlinarith
  have hrat : ∃ r : ℚ, 0≤r ∧ r≤1 ∧ |(r:ℝ)-a|≤γ/2 := by
    by_cases ha : a=1
    · exact ⟨1,by norm_num,by norm_num,by rw [ha]; simp; positivity⟩
    · have hlt : a<min 1 (a+γ/2) := lt_min (lt_of_le_of_ne ha1 ha) (by linarith)
      obtain ⟨r,hr0,hr1⟩ := exists_rat_btwn hlt
      have hR0 : (0:ℚ)≤r := by exact_mod_cast (ha0.trans hr0).le
      have hR1 : r≤(1:ℚ) := by exact_mod_cast (hr1.trans_le (min_le_left _ _)).le
      refine ⟨r,hR0,hR1,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hr0.le)]
      linarith [hr1.trans_le (min_le_right 1 (a+γ/2))]
  obtain ⟨r,hr0,hr1,hr⟩ := hrat
  refine ⟨mixQuery q (pureQuery (setProfile x) (setProfile y)) r ⟨hr0,hr1⟩,a,hal,?_⟩
  intro m hm
  rw [queryScore_mix,queryScore_pure,score_set_set]
  change |(r:ℝ)*queryScore g m q+(1-(r:ℝ))*b-a*(queryScore g m q-c)|≤γ
  have he : (r:ℝ)*queryScore g m q+(1-(r:ℝ))*b-a*(queryScore g m q-c) =
      ((r:ℝ)-a)*(queryScore g m q-b) := by nlinarith
  rw [he,abs_mul]
  have h1 := queryScore_bound g m q hm hgb
  have h2 := hgb x y
  have hdiff : |queryScore g m q-b|≤2 := by
    rw [abs_le] at h1 ⊢
    dsimp [b] at *
    constructor <;> linarith [h2.1,h2.2]
  exact (mul_le_mul hr hdiff (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)

#print axioms queryScore_pure
#print axioms score_set_set
#print axioms queryScore_mix
#print axioms queryScore_bound
#print axioms native_anchor_cut
end
end O35Formal
namespace O35Formal
noncomputable section

/-- Every noisy response to a legal rational threshold probe has a
uniform one-sided error bound whenever the physical score is separated
from the cut. The table may otherwise be arbitrary. -/
theorem native_anchor_response {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) (hz : 0≤ζ ∧ ζ<1/2)
    (q : Query) (g : ℝ) (hg : 0<g) :
    (g≤queryScore (gap u) w.truth q →
      1-w.observed q ≤ ζ+(1-2*ζ)*δ/g) ∧
    (queryScore (gap u) w.truth q≤-g →
      w.observed q ≤ ζ+(1-2*ζ)*δ/g) := by
  have hpos : 0≤1-2*ζ := by linarith [hz.2]
  have hp := w.probability q
  have hlegal := w.legal q
  let s := queryScore (gap u) w.truth q
  change regret s (w.clean q) ≤ δ at hlegal
  constructor
  · intro hs
    have hs' : g≤s := hs
    have h0 : 0≤s := hg.le.trans hs'
    unfold regret at hlegal
    rw [max_eq_left h0,max_eq_right (neg_nonpos.mpr h0),zero_mul,add_zero] at hlegal
    have h := mul_le_mul_of_nonneg_right hs' (sub_nonneg.mpr hp.2)
    have hclean : 1-w.clean q≤δ/g := (le_div_iff₀ hg).2 (by nlinarith)
    have hh := mul_le_mul_of_nonneg_left hclean hpos
    unfold World.observed corrupt
    calc
      _ = ζ+(1-2*ζ)*(1-w.clean q) := by ring
      _ ≤ ζ+(1-2*ζ)*(δ/g) := by linarith
      _ = _ := by ring
  · intro hs
    have hs' : s≤-g := hs
    have h0 : s≤0 := by linarith
    unfold regret at hlegal
    rw [max_eq_right h0,max_eq_left (neg_nonneg.mpr h0),zero_mul,zero_add] at hlegal
    have h := mul_le_mul_of_nonneg_right (show g≤-s by linarith) hp.1
    have hclean : w.clean q≤δ/g := (le_div_iff₀ hg).2 (by nlinarith)
    have hh := mul_le_mul_of_nonneg_left hclean hpos
    unfold World.observed corrupt
    calc
      _ ≤ ζ+(1-2*ζ)*(δ/g) := by linarith
      _ = _ := by ring

#print axioms native_anchor_response
end
end O35Formal

