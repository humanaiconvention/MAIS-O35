import CompactPanel
open Set Finset
namespace O35Formal
noncomputable section

def bitReal (b : Bool) : ℝ := if b then 1 else 0
def bernWeight {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (b : I → Bool) : ℝ :=
  ∏ i, bitMass (p i) (b i)

theorem bernWeight_nonneg {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i,0 ≤ p i ∧ p i ≤ 1) (b : I → Bool) : 0 ≤ bernWeight p b := by
  unfold bernWeight
  apply Finset.prod_nonneg
  intro i _
  cases h : b i
  · simpa [bitMass,h] using sub_nonneg.mpr (hp i).2
  · simpa [bitMass,h] using (hp i).1

theorem bernWeight_sum {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    ∑ b : I → Bool,bernWeight p b=1 := by
  classical
  unfold bernWeight
  rw [← Fintype.prod_sum]
  simp [Fintype.sum_bool,bitMass]

def centeredBit {I : Type*} (p : I → ℝ) (b : I → Bool) (i : I) : ℝ := bitReal (b i)-p i

theorem centered_self_bound {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i,0 ≤ p i ∧ p i ≤ 1) (i : I) :
    (∑ b : I → Bool, bernWeight p b * (centeredBit p b i*centeredBit p b i)) ≤ 1 := by
  have hbound (b : I → Bool) : centeredBit p b i*centeredBit p b i ≤ 1 := by
    cases h : b i <;> simp [centeredBit,bitReal,h] <;>
      nlinarith [(hp i).1,(hp i).2,mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)]
  calc
    _ ≤ ∑ b : I → Bool, bernWeight p b * 1 :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hbound b) (bernWeight_nonneg p hp b))
    _ = 1 := by simp [bernWeight_sum]

theorem centered_cross_zero {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (i j : I) (hne : i≠j) :
    ∑ b : I → Bool, bernWeight p b*(centeredBit p b i*centeredBit p b j)=0 := by
  classical
  let f := fun k (b : Bool) => (if k=i then bitReal b-p k else 1)*(if k=j then bitReal b-p k else 1)
  have hprod (b : I → Bool) : (∏ k,f k (b k))=centeredBit p b i*centeredBit p b j := by
    unfold f centeredBit
    rw [Finset.prod_mul_distrib]
    simp
  have hfactor : (∑ b : I → Bool, bernWeight p b*(centeredBit p b i*centeredBit p b j)) =
      ∑ b : I → Bool,∏ k, bitMass (p k) (b k)*f k (b k) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.prod_mul_distrib,hprod]
    rfl
  rw [hfactor,← Fintype.prod_sum (fun (k : I) (b : Bool) => bitMass (p k) b*f k b)]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [f,hne,Fintype.sum_bool,bitMass,bitReal]
  ring

theorem centered_sum_square_bound {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : I → ℝ) (hp : ∀ i,0 ≤ p i ∧ p i ≤ 1) (a : J → I) (ha : Function.Injective a) :
    (∑ b : I → Bool, bernWeight p b*(∑ j : J, centeredBit p b (a j))^2) ≤ Fintype.card J := by
  classical
  have hrow (b : I → Bool) : bernWeight p b*(∑ j : J, centeredBit p b (a j))^2 =
      ∑ i : J,∑ j : J,bernWeight p b*(centeredBit p b (a i)*centeredBit p b (a j)) := by
    rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have heq : (∑ i : J, ∑ b : I → Bool, ∑ j : J, bernWeight p b*(centeredBit p b (a i)*centeredBit p b (a j))) =
      ∑ i : J,∑ j : J,∑ b : I → Bool, bernWeight p b*(centeredBit p b (a i)*centeredBit p b (a j)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [heq]
  calc
    _ = ∑ i : J, ∑ b : I → Bool, bernWeight p b*(centeredBit p b (a i)*centeredBit p b (a i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        exact centered_cross_zero p (a i) (a j) (fun h => hj (ha h).symm)
      · simp
    _ ≤ ∑ _ : J,(1:ℝ) := Finset.sum_le_sum (fun i _ => centered_self_bound p hp (a i))
    _ = Fintype.card J := by simp

def blockEstimate {I J : Type*} [Fintype J] [DecidableEq J] (a : J → I) (b : I → Bool) : ℝ :=
  (∑ j : J, bitReal (b (a j)))/(Fintype.card J : ℝ)

theorem blockEstimate_centered {I J : Type*} [Fintype J] [DecidableEq J]
    (p : I → ℝ) (a : J → I) (b : I → Bool) (c : ℝ)
    (hcard : 0 < Fintype.card J) (hp : ∀ j,p (a j)=c) :
    blockEstimate a b-c=(∑ j : J,centeredBit p b (a j))/(Fintype.card J : ℝ) := by
  unfold blockEstimate centeredBit
  simp_rw [hp]
  rw [Finset.sum_sub_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcard)
  field_simp

theorem blockEstimate_bad_bound {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (p : I → ℝ)
    (hp : ∀ i,0 ≤ p i ∧ p i ≤ 1) (a : J → I) (ha : Function.Injective a)
    (c : ℝ) (hc : ∀ j,p (a j)=c) (hn : 0 < Fintype.card J)
    (e : ℝ) (he : 0 < e) :
    (∑ b : I → Bool,bernWeight p b*(if e < |blockEstimate a b-c| then 1 else 0)) ≤
      1/((Fintype.card J : ℝ)*e^2) := by
  let N : ℝ := Fintype.card J
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hden : 0 < N^2*e^2 := by positivity
  have hbound (b : I → Bool) :
      (if e < |blockEstimate a b-c| then 1 else 0) ≤
        (∑ j : J, centeredBit p b (a j))^2/(N^2*e^2) := by
    split
    · rename_i h
      rw [blockEstimate_centered p a b c hn hc, abs_div, abs_of_pos hN] at h
      have hh := (lt_div_iff₀ hN).1 h
      apply (le_div_iff₀ hden).2
      simp only [one_mul]
      have hsq : (e*N)^2 < |∑ j : J,centeredBit p b (a j)|^2 := by
        nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < |∑ j : J,centeredBit p b (a j)|+e*N by positivity)]
      rw [sq_abs] at hsq
      nlinarith
    · positivity
  calc
    _ ≤ ∑ b : I → Bool, bernWeight p b*((∑ j : J, centeredBit p b (a j))^2/(N^2*e^2)) :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hbound b) (bernWeight_nonneg p hp b))
    _ = (∑ b : I → Bool,bernWeight p b*(∑ j : J,centeredBit p b (a j))^2)/(N^2*e^2) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ N/(N^2*e^2) := div_le_div_of_nonneg_right (centered_sum_square_bound p hp a ha) hden.le
    _ = 1/(N*e^2) := by field_simp

#print axioms bernWeight_nonneg
#print axioms bernWeight_sum
#print axioms centered_self_bound
#print axioms centered_cross_zero
#print axioms centered_sum_square_bound
#print axioms blockEstimate_centered
#print axioms blockEstimate_bad_bound
end
end O35Formal
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def scheduledTree {Q Y : Type} : (n : ℕ) → (Fin n → Q) →
    ((Fin n → Bool) → Y) → FullTree Q Y n
  | 0,_,report => report (fun i => Fin.elim0 i)
  | n+1,q,report =>
    (q 0,scheduledTree n (fun i => q i.succ) (fun b => report (Fin.cons false b)),
      scheduledTree n (fun i => q i.succ) (fun b => report (Fin.cons true b)))

theorem scheduledTree_risk {Q Y : Type} (p : Q → ℝ) (loss : Y → ℝ) :
    ∀ (n : ℕ) (q : Fin n → Q) (report : (Fin n → Bool) → Y),
      fullRisk p loss n (scheduledTree n q report) =
        ∑ b : Fin n → Bool,bernWeight (fun i => p (q i)) b*loss (report b) := by
  intro n
  induction n with
  | zero =>
    intro q report
    simp [scheduledTree,fullRisk,bernWeight]
    congr 2
  | succ n ih =>
    intro q report
    simp only [scheduledTree,fullRisk,ih]
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n+1) → Bool) := Fin.consEquiv (fun _ => Bool)
    have hsum := e.sum_comp (fun b => bernWeight (fun i => p (q i)) b*loss (report b))
    rw [← hsum]
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have he (b : Bool) (t : Fin n → Bool) : e (b,t)=Fin.cons b t := rfl
    simp_rw [he,bernWeight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp only [bitMass,if_true,if_false, Bool.false_eq_true]
    rw [Finset.mul_sum,Finset.mul_sum]
    ring_nf

theorem scheduledTree_free {Q Y : Type} (c : Q → ℝ) :
    ∀ (n : ℕ) (q : Fin n → Q) (report : (Fin n → Bool) → Y),
      (∀ i,c (q i)=0) → fairCost c n (scheduledTree n q report)=0 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro q report hq
    simp only [scheduledTree,fairCost,hq,ih _ _ (fun i => hq i.succ),add_zero,zero_div]

theorem finite_panel_gauge (S : Finset NativeLabel) :
    ∃ c : NativeLabel → ℝ, (∀ q,0 ≤ c q) ∧ (∀ R : ℝ,{q | c q ≤ R}.Finite) ∧
      ∀ q ∈ S,c q=0 := by
  classical
  let c := fun q : NativeLabel => if q ∈ S then 0 else chosenGauge 0 id q
  refine ⟨c,?_,?_,?_⟩
  · intro q
    unfold c
    split
    · norm_num
    · exact chosenGauge_nonneg 0 id q
  · intro R
    apply ((Set.Finite.union (chosenGauge_coercive 0 id R) S.finite_toSet)).subset
    intro q hq
    by_cases hS : q ∈ S
    · exact Or.inr hS
    · exact Or.inl (by simpa [c,hS] using hq)
  · intro q hq; simp [c,hq]

#print axioms scheduledTree_risk
#print axioms scheduledTree_free
#print axioms finite_panel_gauge
end
end O35Formal
open Set Finset MeasureTheory Topology
namespace O35Formal
noncomputable section

def scheduleLikelihood {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam δ ζ u K) {n : ℕ} (q : Fin n → Query) (b : Fin n → Bool) : ℝ :=
  bernWeight (fun i => w.observed (q i)) b

/-- Finite-prior synthesis of a fixed public schedule with randomized terminal
reports. The actual output is one uniform policy law, not a prior-dependent
report. -/
theorem native_schedule_mixture_feasible (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (n : ℕ)
    (q : Fin n → Query) (D : (Fin n → Bool) → NativePolicy 0)
    (hD : ∀ w : World lam δ ζ u K,
      (∑ b : Fin n → Bool,scheduleLikelihood w q b*nativeExpectedRisk w 0 (D b)) ≤ ε) :
    nativeFeasible lam δ ζ u K ε n := by
  classical
  let qs : Finset NativeLabel := Finset.univ.image (fun i => some (q i))
  obtain ⟨c,hc,hco,hfree⟩ := finite_panel_gauge qs
  apply native_finite_prior_to_uniform lam δ ζ u K hlam hz ε n c hc hco
  intro W z hz0 e he
  let weight := fun (b : Fin n → Bool) (w : ↥W) => z (some w)*scheduleLikelihood w.val q b
  let L := fun (b : Fin n → Bool) (y : NativeReportSpace) =>
    ∑ w : ↥W,weight b w*nativeReportLoss w.val.truth y
  have hcont : ∀ b,Continuous (L b) := by
    intro b
    apply continuous_finset_sum
    intro w _
    exact continuous_const.mul (nativeReportLoss_continuous w.val.truth)
  have hmin : ∀ b, ∃ y : NativeReportSpace, ∀ y',L b y ≤ L b y' := by
    intro b
    obtain ⟨y,hy,hm⟩ := (isCompact_univ : IsCompact (univ : Set NativeReportSpace)).exists_isMinOn
      (show (univ : Set NativeReportSpace).Nonempty from ⟨bareReport,mem_univ _⟩) (hcont b).continuousOn
    exact ⟨y,fun y' => hm (mem_univ y')⟩
  choose y hy using hmin
  let t := scheduledTree n (fun i => some (q i)) y
  have hcost : fairCost c n t=0 := scheduledTree_free c n _ _ (fun i => hfree _ (Finset.mem_image.2 ⟨i,mem_univ _,rfl⟩))
  have htree (w : World lam δ ζ u K) :
    nativeFullRisk w n t = ∑ b : Fin n → Bool,scheduleLikelihood w q b * nativeReportLoss w.truth (y b) := by
    exact scheduledTree_risk (nativeLabelMean w) (nativeReportLoss w.truth) n _ _
  have hAvg : ∀ b, L b (y b) ≤ ∑ w : ↥W,weight b w*nativeExpectedRisk w.val 0 (D b) := by
    intro b
    let M : Measure (NativePurePolicy 0) := D b
    have hI : ∀ w : ↥W, Integrable (fun t : NativePurePolicy 0 => nativeReportLoss w.val.truth t) M := by
      intro w
      apply Integrable.of_bound (nativeFullRisk_continuous w.val 0).aestronglyMeasurable 1
      filter_upwards with t
      change |nativeFullRisk w.val 0 t| ≤ 1
      rw [abs_of_nonneg (nativeFullRisk_bounds w.val hlam hz 0 t).1]
      exact (nativeFullRisk_bounds w.val hlam hz 0 t).2
    have hJ : Integrable (fun t : NativePurePolicy 0 => L b t) M := by
      unfold L
      exact integrable_finsetSum _ (fun w _ => (hI w).const_mul (weight b w))
    have h := integral_mono (integrable_const (L b (y b))) hJ (fun t => hy b t)
    have h' : L b (y b) ≤ ∫ t : NativePurePolicy 0,L b t ∂M := by simpa [M] using h
    unfold L at h'
    rw [integral_finsetSum _ (fun w _ => (hI w).const_mul (weight b w))] at h'
    have heq : (∑ w : ↥W,∫ t : NativePurePolicy 0,weight b w*nativeReportLoss w.val.truth t ∂M) =
        ∑ w : ↥W,weight b w*nativeExpectedRisk w.val 0 (D b) := by
      apply Finset.sum_congr rfl
      intro w _
      change (∫ t : NativePurePolicy 0,weight b w*nativeReportLoss w.val.truth t ∂M) =
        weight b w*(∫ t : NativePurePolicy 0,nativeReportLoss w.val.truth t ∂M)
      exact integral_const_mul _ _
    rw [heq] at h'
    exact h'

  refine ⟨t,?_⟩
  have heq : (∑ i, z i*nativeConstraint (S:=W) c t i) =
      ∑ w : ↥W,z (some w)* nativeFullRisk w.val n t := by
    rw [Fintype.sum_option]
    simp [nativeConstraint,hcost]
  rw [heq,Fintype.sum_option]
  simp only [nativeTarget,mul_one]
  calc
    _ = ∑ b : Fin n → Bool,L b (y b) := by
      simp_rw [htree,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      unfold L weight
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ ≤ ∑ b : Fin n → Bool,∑ w : ↥W,weight b w*nativeExpectedRisk w.val 0 (D b) :=
      Finset.sum_le_sum (fun b _ => hAvg b)
    _ = ∑ w : ↥W,z (some w)*(∑ b : Fin n → Bool,scheduleLikelihood w.val q b*nativeExpectedRisk w.val 0 (D b)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      unfold weight
      ring
    _ ≤ ∑ w : ↥W,z (some w)*ε :=
      Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hD w.val) (hz0 (some w)))
    _ ≤ z none+(∑ w : ↥W,z (some w)*ε)+e := by linarith [hz0 none]

#print axioms native_schedule_mixture_feasible
end
end O35Formal
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

theorem native_noReadRisk_le_one {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (w : World lam δ ζ u K)
    (μ : NativePolicy 0) : nativeExpectedRisk w 0 μ ≤ 1 := by
  let M : Measure (NativePurePolicy 0) := μ
  have hI : Integrable (nativeFullRisk w 0) M := by
    apply Integrable.of_bound (nativeFullRisk_continuous w 0).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds w hlam hz 0 t).1]
    exact (nativeFullRisk_bounds w hlam hz 0 t).2
  have h := integral_mono hI (integrable_const (1:ℝ)) (fun t => (nativeFullRisk_bounds w hlam hz 0 t).2)
  simpa [nativeExpectedRisk,M] using h

/-- Existence of a uniformly successful finite sampled-action policy at every
target strictly above the exact ambiguity floor on compact admissible loci.
This is a fully constructive finite-panel existence proof (not a claimed
sharp bound on the size of the panel). -/
theorem native_above_floor_feasible {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (hK : IsCompact {x : NativeReportSpace | coordModel x ∈ K ∧ admissible lam (coordModel x)})
    (ε : ℝ) (he : nativeAmbiguityFloor lam δ u K < ε) :
    ∃ n : ℕ,nativeFeasible lam δ ζ u K ε n := by
  classical
  let F := nativeAmbiguityFloor lam δ u K
  let d := (ε-F)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hF : 0 ≤ F := (native_ambiguity_floor_bounds hlam).1
  obtain ⟨S,e,hE,D,hD⟩ := native_finite_panel_decoder hlam hz.2 hK d hd
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((S.card:ℝ)/(d*e^2)))
  have hkp : 0 < (k:ℝ) := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hk)
  have hkNat : 0 < k := by exact_mod_cast hkp
  have hden : 0 < d*e^2 := by positivity
  have hk' : (S.card:ℝ)/(d*e^2) < k := (le_max_right _ _).trans_lt hk
  have hbadcap : (S.card:ℝ)/((k:ℝ)*e^2) ≤ d := by
    apply (div_le_iff₀ (by positivity : 0 < (k:ℝ)*e^2)).2
    have h := (div_lt_iff₀ hden).1 hk'
    linarith [show (k:ℝ)*(d*e^2)=d*((k:ℝ)*e^2) by ring]
  let I := ↥S × Fin k
  let n := Fintype.card I
  let a : I ≃ Fin n := Fintype.equivFin I
  let q : Fin n → Query := fun i => (a.symm i).1.val
  let block := fun (s : ↥S) (j : Fin k) => a (s,j)
  let estimate := fun (b : Fin n → Bool) (q' : Query) =>
    if h : q' ∈ S then blockEstimate (block ⟨q',h⟩) b else 0
  refine ⟨n,native_schedule_mixture_feasible lam δ ζ u K hlam hz ε n q (fun b => D (estimate b)) ?_⟩
  intro w
  let p := fun i : Fin n => w.observed (q i)
  have hp : ∀ i,0 ≤ p i ∧ p i ≤ 1 := fun i => w.observed_bounds hz (q i)
  have hblock (s : ↥S) : (∑ b : Fin n → Bool,bernWeight p b*
      (if e < |estimate b s.val-w.observed s.val| then 1 else 0)) ≤ 1/((k:ℝ)*e^2) := by
    have hinj : Function.Injective (block s) := by
      intro i j hij
      exact congrArg Prod.snd (a.injective hij)
    have hconst : ∀ j,p (block s j)=w.observed s.val := by intro j; simp [p,q,block]
    have hb := blockEstimate_bad_bound p hp (block s) hinj (w.observed s.val) hconst
      (by simpa only [Fintype.card_fin] using hkNat) e hE
    simpa [estimate,s.property,Fintype.card_fin] using hb
  let bad := fun b : Fin n → Bool => if ∃ s : ↥S,e < |estimate b s.val-w.observed s.val| then (1:ℝ) else 0
  have hflag (b : Fin n → Bool) : bad b ≤
      ∑ s : ↥S,if e < |estimate b s.val-w.observed s.val| then (1:ℝ) else 0 := by
    unfold bad
    split
    · rename_i hex
      obtain ⟨s,hs⟩ := hex
      have h := Finset.single_le_sum
        (f:=fun s : ↥S => if e < |estimate b s.val-w.observed s.val| then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_univ s)
      simpa [hs] using h
    · exact Finset.sum_nonneg (fun s _ => by split <;> norm_num)
  have hbad : ∑ b : Fin n → Bool,bernWeight p b*bad b ≤ d := by
    calc
      _ ≤ ∑ b : Fin n → Bool,bernWeight p b*(∑ s : ↥S,
          if e < |estimate b s.val-w.observed s.val| then (1:ℝ) else 0) :=
        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hflag b) (bernWeight_nonneg p hp b))
      _ = ∑ s : ↥S,∑ b : Fin n → Bool,bernWeight p b*
          (if e < |estimate b s.val-w.observed s.val| then 1 else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ _ : ↥S,1/((k:ℝ)*e^2) := Finset.sum_le_sum (fun s _ => hblock s)
      _ = (S.card:ℝ)/((k:ℝ)*e^2) := by simp [div_eq_mul_inv]
      _ ≤ d := hbadcap
  have hrisk (b : Fin n → Bool) : nativeExpectedRisk w 0 (D (estimate b)) ≤ F+d+bad b := by
    unfold bad
    split
    · exact (native_noReadRisk_le_one hlam hz w _).trans (by linarith)
    · rename_i hgood
      have hg : ∀ q' ∈ S,|estimate b q'-w.observed q'| ≤ e := by
        intro q' hq
        exact le_of_not_gt (fun h => hgood ⟨⟨q',hq⟩,h⟩)
      have hh := hD w (estimate b) hg
      dsimp [F]
      linarith
  change (∑ b : Fin n → Bool,bernWeight p b*nativeExpectedRisk w 0 (D (estimate b))) ≤ ε
  calc
    _ ≤ ∑ b : Fin n → Bool,bernWeight p b*(F+d+bad b) :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hrisk b) (bernWeight_nonneg p hp b))
    _ = F+d+(∑ b : Fin n → Bool,bernWeight p b*bad b) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,bernWeight_sum]
      ring
    _ ≤ ε := by
      have hh : F+d+d=ε := by dsimp [d]; ring
      linarith [hbad]

#print axioms native_noReadRisk_le_one
#print axioms native_above_floor_feasible
end
end O35Formal
open Set
namespace O35Formal
noncomputable section

/-- The public variational acquisition price is finite strictly above the
ambiguity floor on every original compact admissible locus, infinite below
it, and at equality is decided by the exact feasibility criterion. -/
theorem native_floor_price_transition (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (hK : IsCompact {x : NativeReportSpace | coordModel x ∈ K ∧ admissible lam (coordModel x)})
    (ε : ℝ) (he : 0 ≤ ε) :
    (nativeAmbiguityFloor lam δ u K < ε → ∃ L,NativePriceBound lam δ ζ u K ε L) ∧
    (ε < nativeAmbiguityFloor lam δ u K → ¬ ∃ L,NativePriceBound lam δ ζ u K ε L) := by
  constructor
  · intro h
    exact (native_finite_price_iff lam δ ζ u K hlam hz ε).1 (native_above_floor_feasible hlam hz hK ε h)
  · intro h hp
    obtain ⟨n,hn⟩ := (native_finite_price_iff lam δ ζ u K hlam hz ε).2 hp
    exact (not_lt_of_ge (native_ambiguity_floor_lower hlam hz ε he n hn)) h

#print axioms native_floor_price_transition
end
end O35Formal
