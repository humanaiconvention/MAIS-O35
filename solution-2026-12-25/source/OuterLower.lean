import AdaptiveMoment
import O34Bridge
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def optimalWorld {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hδ : 0≤δ) (m : Model) (hm : m∈K) (ha : admissible lam m) : World lam δ ζ u K where
  truth := m
  in_locus := hm
  margin := ha
  clean := fun q => if 0≤queryScore (gap u) m q then 1 else 0
  probability := by intro q; split <;> norm_num
  legal := by
    intro q
    split
    · rename_i h
      simp [regret,max_eq_left h,max_eq_right (neg_nonpos.mpr h),hδ]
    · rename_i h
      have h' := le_of_not_ge h
      simp [regret,max_eq_right h',max_eq_left (neg_nonneg.mpr h'),hδ]

theorem optimalLabel_cases {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hδ : 0≤δ) (m : Model) (hm : m∈K) (ha : admissible lam m) (q : NativeLabel) :
    nativeLabelMean (optimalWorld (ζ:=ζ) (u:=u) hδ m hm ha) q=ζ ∨
    nativeLabelMean (optimalWorld (ζ:=ζ) (u:=u) hδ m hm ha) q=1-ζ ∨
    nativeLabelMean (optimalWorld (ζ:=ζ) (u:=u) hδ m hm ha) q=1/2 := by
  cases q with
  | none => exact Or.inr (Or.inr rfl)
  | some q =>
    change corrupt ζ (if 0≤queryScore (gap u) m q then 1 else 0)=ζ ∨
      corrupt ζ (if 0≤queryScore (gap u) m q then 1 else 0)=1-ζ ∨
      corrupt ζ (if 0≤queryScore (gap u) m q then 1 else 0)=1/2
    split
    · right; left; unfold corrupt; ring
    · left; unfold corrupt; ring

theorem adaptiveSecondMoment {Q Y : Type} (p : Q→ℝ) (B : ℝ) (hB : 0≤B)
    (hread : ∀ q,p q^2+(1-p q)^2≤B) :
    ∀ n (t : FullTree Q Y n), (∑ b : Fin n→Bool,adaptiveProb p n t b^2)≤B^n := by
  intro n
  induction n with
  | zero => intro t; simp [adaptiveProb]
  | succ n ih =>
    intro t
    let e : (Bool × (Fin n→Bool)) ≃ (Fin (n+1)→Bool) := Fin.consEquiv (fun _ => Bool)
    have hsum := e.sum_comp (fun b => adaptiveProb p (n+1) t b^2)
    rw [← hsum,Fintype.sum_prod_type,Fintype.sum_bool]
    have he (b : Bool) (a : Fin n→Bool) : e (b,a)=Fin.cons b a := rfl
    simp_rw [he,adaptiveProb,Fin.cons_zero,Fin.tail_cons,mul_pow]
    simp only [bitMass,if_true,if_false,Bool.false_eq_true]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ p t.1^2*B^n+(1-p t.1)^2*B^n :=
        add_le_add (mul_le_mul_of_nonneg_left (ih t.2.2) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (ih t.2.1) (sq_nonneg _))
      _ = (p t.1^2+(1-p t.1)^2)*B^n := by ring
      _ ≤ B*B^n := mul_le_mul_of_nonneg_right (hread t.1) (pow_nonneg hB _)
      _ = B^(n+1) := by rw [pow_succ]; ring

theorem optimal_second_read {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hδ : 0≤δ) (hz : 0≤ζ ∧ ζ<1/2) (m : Model) (hm : m∈K) (ha : admissible lam m)
    (q : NativeLabel) :
    nativeLabelMean (optimalWorld (ζ:=ζ) (u:=u) hδ m hm ha) q^2+
    (1-nativeLabelMean (optimalWorld (ζ:=ζ) (u:=u) hδ m hm ha) q)^2≤ζ^2+(1-ζ)^2 := by
  rcases optimalLabel_cases (ζ:=ζ) (u:=u) hδ m hm ha q with h|h|h <;> rw [h] <;> nlinarith [sq_nonneg (ζ-1/2)]

theorem nativeModelDistance_report_triangle (m m' : Model) (y : Report)
    (hm : physicalTruth m) (hm' : physicalTruth m') :
    nativeModelDistance m m'≤physicalLoss m y+physicalLoss m' y := by
  unfold nativeModelDistance physicalLoss
  by_cases hg : m.graph=m'.graph
  · rw [if_pos hg]
    by_cases hy : m.graph=y.graph
    · rw [if_pos hy,if_pos (hg.symm.trans hy)]
      exact (diam3_triangle m.theta y.theta m'.theta).trans_eq (by rw [diam3_symm y.theta m'.theta]; rfl)
    · rw [if_neg hy,if_neg (fun h => hy (hg.trans h))]
      linarith [diam3_le_one _ _ hm hm']
  · rw [if_neg hg]
    by_cases hy : m.graph=y.graph
    · rw [if_pos hy,if_neg (fun h => hg (hy.trans h.symm))]
      have h := diam3_nonneg m.theta y.theta
      exact le_add_of_nonneg_left h
    · rw [if_neg hy]
      split
      · exact le_add_of_nonneg_right (diam3_nonneg m'.theta y.theta)
      · norm_num

/-- Packing lower bound via a second-moment argument on the actual shared
adaptive transcript. It has the correct uniform quadratic noise order
without assuming fixed queries or an asymptotic information theorem. -/
theorem native_packing_lower {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0≤lam) (hδ : 0≤δ) (hz : 0≤ζ ∧ ζ<1/2)
    (M n : ℕ) (hM : 0<M) (m : Fin M→Model)
    (hm : ∀ i,m i∈K ∧ admissible lam (m i)) (r ε : ℝ) (hr : 0<r) (he : ε≤r/2)
    (hpack : ∀ i j,i≠j → 2*r≤nativeModelDistance (m i) (m j))
    (hf : nativeFeasible lam δ ζ u K ε n) :
    (M:ℝ)≤4*(1+(1-2*ζ)^2)^n := by
  classical
  let w := fun i => optimalWorld (ζ:=ζ) (u:=u) hδ (m i) (hm i).1 (hm i).2
  let B := ζ^2+(1-ζ)^2
  have hB : 0≤B := by dsimp [B]; positivity
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hpoint (t : NativePurePolicy n) :
      r*((M:ℝ)-Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n))≤∑ i,nativeFullRisk (w i) n t := by
    let P := fun (z : Fin M × (Fin n→Bool)) => adaptiveProb (nativeLabelMean (w z.1)) n t z.2
    let good := fun (z : Fin M × (Fin n→Bool)) =>
      if nativeReportLoss (m z.1) (adaptiveReport n t z.2)<r then (1:ℝ) else 0
    have hP : ∀ z,0≤P z := fun z => adaptiveProb_nonneg _ (nativeLabelMean_bounds (w z.1) hz) n t z.2
    have hgood_sq : ∀ z,good z^2=good z := by intro z; unfold good; split <;> norm_num
    have hgoodSum : ∀ b : Fin n→Bool,(∑ i : Fin M,good (i,b))≤1 := by
      intro b
      by_cases h : ∃ i,nativeReportLoss (m i) (adaptiveReport n t b)<r
      · obtain ⟨i,hi⟩ := h
        rw [Finset.sum_eq_single i]
        · simp [good,hi]
        · intro j _ hji
          have hn : ¬nativeReportLoss (m j) (adaptiveReport n t b)<r := by
            intro hj
            have htri := nativeModelDistance_report_triangle (m i) (m j) (reportOf (adaptiveReport n t b))
              (admissible_truth lam (m i) hlam (hm i).2) (admissible_truth lam (m j) hlam (hm j).2)
            have h0 := hpack i j (Ne.symm hji)
            change _≤nativeReportLoss (m i) (adaptiveReport n t b)+nativeReportLoss (m j) (adaptiveReport n t b) at htri
            linarith
          simp [good,hn]
        · simp
      · have hz0 : ∀ i,good (i,b)=0 := by
          intro i; exact if_neg (fun hi => h ⟨i,hi⟩)
        simp [hz0]
    have hcount : ∑ z,good z^2≤(2:ℝ)^n := by
      simp_rw [hgood_sq]
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Fin n→Bool,(1:ℝ) := Finset.sum_le_sum (fun b _ => hgoodSum b)
        _ = _ := by simp [Fintype.card_fun]
    have h2 : ∑ z,P z^2≤(M:ℝ)*B^n := by
      rw [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ _ : Fin M,B^n := Finset.sum_le_sum (fun i _ =>
          adaptiveSecondMoment _ B hB (optimal_second_read hδ hz (m i) (hm i).1 (hm i).2) n t)
        _ = _ := by simp
    let success := ∑ z,P z*good z
    have hs0 : 0≤success := Finset.sum_nonneg (fun z _ => mul_nonneg (hP z) (by unfold good; split <;> norm_num))
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin M × (Fin n→Bool))) P good
    have hs2 : success^2≤(M:ℝ)*(1+(1-2*ζ)^2)^n := by
      have hh := hCS.trans (mul_le_mul h2 hcount (Finset.sum_nonneg (fun z _ => sq_nonneg _))
        (mul_nonneg hM'.le (pow_nonneg hB _)))
      have hb : 2*B=1+(1-2*ζ)^2 := by dsimp [B]; ring
      rw [← hb,mul_pow]
      simpa [success,mul_assoc,mul_comm,mul_left_comm] using hh
    have hsucc : success≤Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n) := by
      exact (Real.le_sqrt hs0 (by positivity)).2 hs2
    have hsum : r*((M:ℝ)-success)≤∑ i,nativeFullRisk (w i) n t := by
      have hprob : ∑ z,P z=(M:ℝ) := by
        rw [Fintype.sum_prod_type]
        unfold P
        simp_rw [adaptiveProb_sum]
        simp
      have heq : r*((M:ℝ)-success)=∑ z,r*(P z*(1-good z)) := by
        rw [← hprob]
        unfold success
        rw [mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro z _; ring
      rw [heq,Fintype.sum_prod_type]
      simp_rw [nativeFullRisk,adaptiveRisk_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro b _
      unfold good
      split
      · simp; exact mul_nonneg (hP (i,b)) (physicalLoss_nonneg (m i) (reportOf (adaptiveReport n t b)))
      · rename_i hn
        have h := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (hP (i,b))
        dsimp [P,w,optimalWorld] at *
        nlinarith
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hsucc _) hr.le).trans hsum
  obtain ⟨μ,hμ⟩ := hf
  let P : Measure (NativePurePolicy n) := μ
  have hI : ∀ i,Integrable (nativeFullRisk (w i) n) P := by
    intro i
    apply Integrable.of_bound (nativeFullRisk_continuous (w i) n).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds (w i) hlam hz n t).1]
    exact (nativeFullRisk_bounds (w i) hlam hz n t).2
  have hi := integral_mono (integrable_const (r*((M:ℝ)-Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n))))
    (integrable_finsetSum _ (fun i _ => hI i)) hpoint
  rw [integral_finsetSum _ (fun i _ => hI i)] at hi
  have hh : r*((M:ℝ)-Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n))≤∑ i,nativeExpectedRisk (w i) n μ := by
    simpa [P,nativeExpectedRisk] using hi
  have hsum : (∑ i,nativeExpectedRisk (w i) n μ)≤(M:ℝ)*ε := by
    calc
      _ ≤ ∑ _ : Fin M,ε := Finset.sum_le_sum (fun i _ => hμ (w i))
      _ = _ := by simp
  have hhalf : (M:ℝ)/2≤Real.sqrt ((M:ℝ)*(1+(1-2*ζ)^2)^n) := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left he hM'.le,mul_pos hr (sub_pos.mpr h)]
  have hs : ((M:ℝ)/2)^2≤(M:ℝ)*(1+(1-2*ζ)^2)^n := (Real.le_sqrt (by positivity) (by positivity)).1 hhalf
  nlinarith [show 0<(M:ℝ) from hM']

#print axioms optimalLabel_cases
#print axioms adaptiveSecondMoment
#print axioms optimal_second_read
#print axioms nativeModelDistance_report_triangle
#print axioms native_packing_lower
end
end O35Formal
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem adaptiveAffinity {Q Y : Type} (p p' : Q→ℝ)
    (hp : ∀ q,0≤p q ∧ p q≤1) (hp' : ∀ q,0≤p' q ∧ p' q≤1)
    (a : ℝ) (ha : 0≤a)
    (hread : ∀ q,a≤Real.sqrt (p q*p' q)+Real.sqrt ((1-p q)*(1-p' q))) :
    ∀ n (t : FullTree Q Y n),a^n≤∑ b : Fin n→Bool,Real.sqrt (adaptiveProb p n t b*adaptiveProb p' n t b) := by
  intro n
  induction n with
  | zero => intro t; simp [adaptiveProb]
  | succ n ih =>
    intro t
    let e : (Bool × (Fin n→Bool)) ≃ (Fin (n+1)→Bool) := Fin.consEquiv (fun _ => Bool)
    have hsum := e.sum_comp (fun b => Real.sqrt (adaptiveProb p (n+1) t b*adaptiveProb p' (n+1) t b))
    rw [← hsum,Fintype.sum_prod_type,Fintype.sum_bool]
    have he (b : Bool) (c : Fin n→Bool) : e (b,c)=Fin.cons b c := rfl
    simp_rw [he,adaptiveProb,Fin.cons_zero,Fin.tail_cons]
    simp only [bitMass,if_true,if_false,Bool.false_eq_true]
    have hpos0 : 0≤(1-p t.1)*(1-p' t.1) := mul_nonneg (sub_nonneg.mpr (hp t.1).2) (sub_nonneg.mpr (hp' t.1).2)
    have hpos1 : 0≤p t.1*p' t.1 := mul_nonneg (hp t.1).1 (hp' t.1).1
    have heq1 (b : Fin n→Bool) :
      Real.sqrt (p t.1*adaptiveProb p n t.2.2 b*(p' t.1*adaptiveProb p' n t.2.2 b)) =
        Real.sqrt (p t.1*p' t.1)*Real.sqrt (adaptiveProb p n t.2.2 b*adaptiveProb p' n t.2.2 b) := by
      rw [show p t.1*adaptiveProb p n t.2.2 b*(p' t.1*adaptiveProb p' n t.2.2 b)=
        (p t.1*p' t.1)*(adaptiveProb p n t.2.2 b*adaptiveProb p' n t.2.2 b) by ring,Real.sqrt_mul hpos1]
    have heq0 (b : Fin n→Bool) :
      Real.sqrt ((1-p t.1)*adaptiveProb p n t.2.1 b*((1-p' t.1)*adaptiveProb p' n t.2.1 b)) =
        Real.sqrt ((1-p t.1)*(1-p' t.1))*Real.sqrt (adaptiveProb p n t.2.1 b*adaptiveProb p' n t.2.1 b) := by
      rw [show (1-p t.1)*adaptiveProb p n t.2.1 b*((1-p' t.1)*adaptiveProb p' n t.2.1 b)=
        ((1-p t.1)*(1-p' t.1))*(adaptiveProb p n t.2.1 b*adaptiveProb p' n t.2.1 b) by ring,Real.sqrt_mul hpos0]
    simp_rw [heq0,heq1,← Finset.mul_sum]
    calc
      a^(n+1) = a*a^n := by rw [pow_succ]; ring
      _ ≤ (Real.sqrt (p t.1*p' t.1)+Real.sqrt ((1-p t.1)*(1-p' t.1)))*a^n :=
        mul_le_mul_of_nonneg_right (hread _) (pow_nonneg ha _)
      _ ≤ _ := by
        have h0 := mul_le_mul_of_nonneg_left (ih t.2.1) (Real.sqrt_nonneg ((1-p t.1)*(1-p' t.1)))
        have h1 := mul_le_mul_of_nonneg_left (ih t.2.2) (Real.sqrt_nonneg (p t.1*p' t.1))
        nlinarith

def oneReadAffinity (ζ : ℝ) := 2*Real.sqrt (ζ*(1-ζ))

theorem oneReadAffinity_le_one (ζ : ℝ) (hz : 0≤ζ ∧ ζ<1/2) : oneReadAffinity ζ≤1 := by
  have hprod : 0≤ζ*(1-ζ) := mul_nonneg hz.1 (by linarith [hz.2])
  have hsq := Real.sq_sqrt hprod
  have hnon := Real.sqrt_nonneg (ζ*(1-ζ))
  unfold oneReadAffinity
  by_contra! h
  nlinarith [sq_nonneg (ζ-1/2)]

theorem optimal_read_affinity {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hδ : 0≤δ) (hz : 0≤ζ ∧ ζ<1/2)
    (m m' : Model) (hm : m∈K) (hm' : m'∈K) (ha : admissible lam m) (ha' : admissible lam m')
    (q : NativeLabel) :
    let p := nativeLabelMean (optimalWorld (ζ:=ζ) (u:=u) hδ m hm ha) q
    let p' := nativeLabelMean (optimalWorld (ζ:=ζ) (u:=u) hδ m' hm' ha') q
    oneReadAffinity ζ≤Real.sqrt (p*p')+Real.sqrt ((1-p)*(1-p')) := by
  dsimp only
  have h1 : 0≤1-ζ := by linarith [hz.2]
  cases q with
  | none =>
    change oneReadAffinity ζ≤Real.sqrt ((1/2:ℝ)*(1/2))+Real.sqrt ((1-1/2)*(1-1/2))
    have hs : Real.sqrt ((1/2:ℝ)*(1/2))=1/2 := by rw [← sq,Real.sqrt_sq (by norm_num)]
    rw [show 1-(1/2:ℝ)=1/2 by norm_num,hs]
    linarith [oneReadAffinity_le_one ζ hz]
  | some q =>
    let p := fun m => if 0≤queryScore (gap u) m q then (1:ℝ) else 0
    change oneReadAffinity ζ≤Real.sqrt (corrupt ζ (p m)*corrupt ζ (p m'))+
      Real.sqrt ((1-corrupt ζ (p m))*(1-corrupt ζ (p m')))
    by_cases h : 0≤queryScore (gap u) m q <;> by_cases h' : 0≤queryScore (gap u) m' q
    · simp [p,h,h',corrupt]
      have he : ζ+(1-2*ζ)=1-ζ := by ring
      rw [he,← sq,← sq,Real.sqrt_sq h1,show 1-(1-ζ)=ζ by ring,Real.sqrt_sq hz.1]
      linarith [oneReadAffinity_le_one ζ hz]
    · simp [p,h,h',corrupt]
      have he : ζ+(1-2*ζ)=1-ζ := by ring
      rw [he,show 1-(1-ζ)=ζ by ring,mul_comm (1-ζ) ζ]
      unfold oneReadAffinity
      linarith
    · simp [p,h,h',corrupt]
      have he : ζ+(1-2*ζ)=1-ζ := by ring
      rw [he,show 1-(1-ζ)=ζ by ring,mul_comm (1-ζ) ζ]
      unfold oneReadAffinity
      linarith
    · simp [p,h,h',corrupt]
      rw [← sq,← sq,Real.sqrt_sq hz.1,Real.sqrt_sq h1]
      linarith [oneReadAffinity_le_one ζ hz]

/-- Reliability obstruction: both states are legal native worlds, sharing
the same observation-selected policy, no restriction on adaptive queries. -/
theorem native_reliability_lower {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0≤lam) (hδ : 0≤δ) (hz : 0≤ζ ∧ ζ<1/2)
    (m m' : Model) (hm : m∈K) (hm' : m'∈K) (ha : admissible lam m) (ha' : admissible lam m')
    (ε : ℝ) (n : ℕ) (hf : nativeFeasible lam δ ζ u K ε n) :
    nativeModelDistance m m'*(4*ζ*(1-ζ))^n/4≤ε := by
  let w := optimalWorld (ζ:=ζ) (u:=u) hδ m hm ha
  let w' := optimalWorld (ζ:=ζ) (u:=u) hδ m' hm' ha'
  let D := nativeModelDistance m m'
  have hD : 0≤D := (nativeModelDistance_bounds hlam m m' ha ha').1
  let a := oneReadAffinity ζ
  have hza : 0≤ζ*(1-ζ) := mul_nonneg hz.1 (by linarith [hz.2])
  have han : 0≤a := by unfold a oneReadAffinity; positivity
  have hpoint (t : NativePurePolicy n) :
      D*a^(2*n)/2≤nativeFullRisk w n t+nativeFullRisk w' n t := by
    let P := fun b : Fin n→Bool => adaptiveProb (nativeLabelMean w) n t b
    let P' := fun b : Fin n→Bool => adaptiveProb (nativeLabelMean w') n t b
    have hp : ∀ b,0≤P b := fun b => adaptiveProb_nonneg _ (nativeLabelMean_bounds w hz) n t b
    have hp' : ∀ b,0≤P' b := fun b => adaptiveProb_nonneg _ (nativeLabelMean_bounds w' hz) n t b
    let A := fun b => min (P b) (P' b)
    let B := fun b => max (P b) (P' b)
    have hA : ∀ b,0≤A b := fun b => le_min (hp b) (hp' b)
    have hB : ∀ b,0≤B b := fun b => (hp b).trans (le_max_left _ _)
    have hmul : ∀ b,A b*B b=P b*P' b := by
      intro b; unfold A B
      rcases le_total (P b) (P' b) with h|h <;> simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,h] <;> ring
    have hBS : ∑ b,B b≤2 := by
      calc
        _ ≤ ∑ b,(P b+P' b) := Finset.sum_le_sum (fun b _ => show B b≤P b+P' b from max_le (le_add_of_nonneg_right (hp' b)) (le_add_of_nonneg_left (hp b)))
        _ = 2 := by unfold P P'; rw [Finset.sum_add_distrib,adaptiveProb_sum,adaptiveProb_sum]; norm_num
    have hh := adaptiveAffinity _ _ (nativeLabelMean_bounds w hz) (nativeLabelMean_bounds w' hz) a han
      (optimal_read_affinity hδ hz m m' hm hm' ha ha') n t
    have hrewrite : (∑ b,Real.sqrt (P b*P' b)) = ∑ b,Real.sqrt (A b)*Real.sqrt (B b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← hmul,Real.sqrt_mul (hA b)]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n→Bool))
      (fun b => Real.sqrt (A b)) (fun b => Real.sqrt (B b))
    simp_rw [Real.sq_sqrt (hA _),Real.sq_sqrt (hB _)] at hCS
    have hlow : a^(2*n)/2≤∑ b,A b := by
      have hh' : a^n≤∑ b,Real.sqrt (P b*P' b) := hh
      rw [hrewrite] at hh'
      have hsq := pow_le_pow_left₀ (pow_nonneg han _) hh' 2
      have hprod := hsq.trans (hCS.trans (mul_le_mul_of_nonneg_left hBS (Finset.sum_nonneg (fun b _ => hA b))))
      rw [← pow_mul,Nat.mul_comm n 2] at hprod
      linarith
    unfold nativeFullRisk
    rw [adaptiveRisk_sum,adaptiveRisk_sum]
    calc
      _ ≤ D*(∑ b,A b) := by linarith [mul_le_mul_of_nonneg_left hlow hD]
      _ = ∑ b,D*A b := by rw [Finset.mul_sum]
      _ ≤ _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro b _
        have hDtri := nativeModelDistance_report_triangle m m' (reportOf (adaptiveReport n t b))
          (admissible_truth lam m hlam ha) (admissible_truth lam m' hlam ha')
        have h0 := mul_le_mul_of_nonneg_right (min_le_left (P b) (P' b))
          (physicalLoss_nonneg m (reportOf (adaptiveReport n t b)))
        have h1 := mul_le_mul_of_nonneg_right (min_le_right (P b) (P' b))
          (physicalLoss_nonneg m' (reportOf (adaptiveReport n t b)))
        have h2 := mul_le_mul_of_nonneg_left hDtri (hA b)
        change D*A b ≤ P b*physicalLoss m (reportOf (adaptiveReport n t b))+
          P' b*physicalLoss m' (reportOf (adaptiveReport n t b))
        nlinarith
  obtain ⟨μ,hμ⟩ := hf
  let P : Measure (NativePurePolicy n) := μ
  have hI : ∀ v : World lam δ ζ u K,Integrable (nativeFullRisk v n) P := by
    intro v
    apply Integrable.of_bound (nativeFullRisk_continuous v n).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds v hlam hz n t).1]
    exact (nativeFullRisk_bounds v hlam hz n t).2
  have h := integral_mono (integrable_const (D*a^(2*n)/2)) ((hI w).add (hI w')) hpoint
  change (∫ _ : NativePurePolicy n,D*a^(2*n)/2 ∂P) ≤ ∫ t,nativeFullRisk w n t+nativeFullRisk w' n t ∂P at h
  rw [integral_add (hI w) (hI w')] at h
  have hh : D*a^(2*n)/2≤nativeExpectedRisk w n μ+nativeExpectedRisk w' n μ := by simpa [P,nativeExpectedRisk] using h
  have hp : a^(2*n)=(4*ζ*(1-ζ))^n := by
    rw [pow_mul]
    congr 1
    unfold a oneReadAffinity
    rw [mul_pow,Real.sq_sqrt hza]
    ring
  rw [hp] at hh
  change D*(4*ζ*(1-ζ))^n/4≤ε
  linarith [hμ w,hμ w']

#print axioms adaptiveAffinity
#print axioms oneReadAffinity_le_one
#print axioms optimal_read_affinity
#print axioms native_reliability_lower
end
end O35Formal
