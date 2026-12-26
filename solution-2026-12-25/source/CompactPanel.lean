import FiberAmbiguity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set MeasureTheory Topology
namespace O35Formal
noncomputable section

def coordModel (x : NativeReportSpace) : Model := ⟨graphOfBit x.1,fun i => (x.2 i : ℝ)⟩
def modelCoord (m : Model) (hm : physicalTruth m) : NativeReportSpace :=
  (if m.graph=.xy then true else false,fun i => ⟨m.theta i,hm i⟩)
theorem coordModel_modelCoord (m : Model) (hm : physicalTruth m) : coordModel (modelCoord m hm)=m := by
  cases m with
  | mk g θ =>
    cases g <;> rfl

def fixedGraphModel (b : Bool) (x : NativeReportSpace) : Model := ⟨graphOfBit b,fun i => (x.2 i : ℝ)⟩

theorem continuous_coordTheta (i : Fin 3) : Continuous (fun x : NativeReportSpace => (x.2 i : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)

theorem continuous_Op {X : Type*} [TopologicalSpace X] (f : X → ℝ) (hf : Continuous f) (j : Fin 4) :
    Continuous (fun x => Op (f x) j) := by
  unfold Op
  split <;> first | exact hf | split <;> first | exact continuous_const.sub hf | split <;> exact continuous_const

theorem continuous_fixedGraphScore (g : Fin 2 → Fin 2 → ℝ) (b : Bool) (i j : Fin 4) :
    Continuous (fun x : NativeReportSpace => score g (fixedGraphModel b x) i j) := by
  unfold score
  simp only [fixedGraphModel]
  apply continuous_finset_sum
  intro a _
  apply continuous_finset_sum
  intro c _
  have hOp0 := continuous_Op (fun x : NativeReportSpace => (x.2 0 : ℝ)) (continuous_coordTheta 0)
    (if graphOfBit b = Graph.xy then i else j)
  have hOp1 := continuous_Op (fun x : NativeReportSpace => (x.2 (if a then 2 else 1) : ℝ))
    (continuous_coordTheta (if a then 2 else 1)) (if graphOfBit b = Graph.xy then j else i)
  have h0 : Continuous (fun x : NativeReportSpace =>
      bitMass (Op (x.2 0) (if graphOfBit b=Graph.xy then i else j)) a) := by
    cases a
    · exact continuous_const.sub hOp0
    · exact hOp0
  have h1 : Continuous (fun x : NativeReportSpace =>
      bitMass (Op (x.2 (if a then 2 else 1)) (if graphOfBit b=Graph.xy then j else i)) c) := by
    cases c
    · exact continuous_const.sub hOp1
    · exact hOp1
  simp only [childParam]
  cases a <;> cases b <;> simp only [graphOfBit, reduceCtorEq, if_true, if_false] at * <;>
    exact (h0.mul h1).mul continuous_const

theorem continuous_coordScore (g : Fin 2 → Fin 2 → ℝ) (i j : Fin 4) :
    Continuous (fun x : NativeReportSpace => score g (coordModel x) i j) := by
  classical
  have he : (fun x : NativeReportSpace => score g (coordModel x) i j) =
      fun x : NativeReportSpace => if x.1=true then score g (fixedGraphModel true x) i j
        else score g (fixedGraphModel false x) i j := by
    funext x
    obtain ⟨b,t⟩ := x
    cases b <;> simp [coordModel,fixedGraphModel]
  rw [he]
  apply Continuous.if _ (continuous_fixedGraphScore g true i j) (continuous_fixedGraphScore g false i j)
  have hcl : IsClopen {x : NativeReportSpace | x.1=true} :=
    (isClopen_discrete ({true}:Set Bool)).preimage continuous_fst
  rw [hcl.frontier_eq]
  simp

theorem continuous_coordQueryScore (g : Fin 2 → Fin 2 → ℝ) (q : Query) :
    Continuous (fun x : NativeReportSpace => queryScore g (coordModel x) q) := by
  unfold queryScore
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact continuous_const.mul (continuous_coordScore g i j)

abbrev TableCube := Query → Icc (0:ℝ) 1
abbrev CoordWorld := NativeReportSpace × TableCube

def coordLegal (lam δ : ℝ) (u : Utility) (K : Set Model) : Set CoordWorld :=
  {x | coordModel x.1 ∈ K ∧ admissible lam (coordModel x.1) ∧
      ∀ q, regret (queryScore (gap u) (coordModel x.1) q) (x.2 q) ≤ δ}

def actualCoord {lam δ ζ : ℝ} {u : Utility} {K : Set Model} (hlam : 0 ≤ lam)
    (w : World lam δ ζ u K) : CoordWorld :=
  (modelCoord w.truth (admissible_truth lam w.truth hlam w.margin),fun q => ⟨w.clean q,w.probability q⟩)

theorem actualCoord_mem {lam δ ζ : ℝ} {u : Utility} {K : Set Model} (hlam : 0 ≤ lam)
    (w : World lam δ ζ u K) : actualCoord hlam w ∈ coordLegal lam δ u K := by
  unfold coordLegal
  change coordModel (modelCoord w.truth (admissible_truth lam w.truth hlam w.margin)) ∈ K ∧
    admissible lam (coordModel (modelCoord w.truth (admissible_truth lam w.truth hlam w.margin))) ∧
    ∀ q, regret (queryScore (gap u) (coordModel (modelCoord w.truth (admissible_truth lam w.truth hlam w.margin))) q)
      (w.clean q) ≤ δ
  rw [coordModel_modelCoord]
  exact ⟨w.in_locus,w.margin,w.legal⟩

def coordActual {lam δ ζ : ℝ} {u : Utility} {K : Set Model} {x : CoordWorld}
    (hx : x ∈ coordLegal lam δ u K) : World lam δ ζ u K :=
  ⟨coordModel x.1,hx.1,hx.2.1,fun q => x.2 q,fun q => (x.2 q).2,hx.2.2⟩

theorem continuous_cleanCoord (q : Query) : Continuous (fun x : CoordWorld => (x.2 q : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply q).comp continuous_snd)

theorem continuous_observedCoord (ζ : ℝ) (q : Query) :
    Continuous (fun x : CoordWorld => corrupt ζ (x.2 q)) :=
  continuous_const.add (continuous_const.mul (continuous_cleanCoord q))

theorem continuous_coordRegret (g : Fin 2 → Fin 2 → ℝ) (q : Query) :
    Continuous (fun x : CoordWorld => regret (queryScore g (coordModel x.1) q) (x.2 q)) := by
  have hs := (continuous_coordQueryScore g q).comp (continuous_fst : Continuous (Prod.fst : CoordWorld → NativeReportSpace))
  have hp := continuous_cleanCoord q
  unfold regret
  exact ((hs.max continuous_const).mul (continuous_const.sub hp)).add ((hs.neg.max continuous_const).mul hp)

theorem coordLegal_compact (lam δ : ℝ) (u : Utility) (K : Set Model)
    (hK : IsCompact {x : NativeReportSpace | coordModel x ∈ K ∧ admissible lam (coordModel x)}) :
    IsCompact (coordLegal lam δ u K) := by
  have he : coordLegal lam δ u K =
      ({x : NativeReportSpace | coordModel x ∈ K ∧ admissible lam (coordModel x)} ×ˢ (univ : Set TableCube)) ∩
      ⋂ q : Query, {x : CoordWorld | regret (queryScore (gap u) (coordModel x.1) q) (x.2 q) ≤ δ} := by
    ext x
    simp [coordLegal,and_assoc]
  rw [he]
  exact (hK.prod isCompact_univ).inter_right
    (isClosed_iInter (fun q => isClosed_le (continuous_coordRegret (gap u) q) continuous_const))

theorem coord_joint_loss_continuous :
    Continuous (fun xy : NativeReportSpace × NativeReportSpace => nativeReportLoss (coordModel xy.1) xy.2) := by
  classical
  let f := fun xy : NativeReportSpace × NativeReportSpace =>
    diam3 (fun k => (xy.1.2 k : ℝ)) (fun k => (xy.2.2 k : ℝ))
  have hf : Continuous f := by
    have h (k : Fin 3) : Continuous (fun xy : NativeReportSpace × NativeReportSpace =>
      |(xy.1.2 k : ℝ) - (xy.2.2 k : ℝ)|) :=
      ((continuous_coordTheta k).comp continuous_fst |>.sub ((continuous_coordTheta k).comp continuous_snd)).abs
    exact (h 0).max ((h 1).max (h 2))
  have he : (fun xy : NativeReportSpace × NativeReportSpace => nativeReportLoss (coordModel xy.1) xy.2) =
      fun xy : NativeReportSpace × NativeReportSpace => if xy.1.1=xy.2.1 then f xy else 1 := by
    funext xy
    obtain ⟨⟨b,x⟩,⟨c,y⟩⟩ := xy
    cases b <;> cases c <;> simp [coordModel,nativeReportLoss,physicalLoss,reportOf,graphOfBit,f,diam3]
  rw [he]
  apply Continuous.if _ hf continuous_const
  have hcl : IsClopen {xy : NativeReportSpace × NativeReportSpace | xy.1.1=xy.2.1} :=
    (isClopen_discrete {bc : Bool × Bool | bc.1=bc.2}).preimage
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  rw [hcl.frontier_eq]
  simp

def coordNoReadRisk (μ : NativePolicy 0) (x : NativeReportSpace) : ℝ :=
  ∫ y : NativePurePolicy 0, nativeReportLoss (coordModel x) y ∂(μ : Measure (NativePurePolicy 0))

theorem continuous_coordNoReadRisk (μ : NativePolicy 0) : Continuous (coordNoReadRisk μ) := by
  letI : OpensMeasurableSpace (NativePurePolicy 0) := ⟨by change borel (NativePurePolicy 0) ≤ borel (NativePurePolicy 0); exact le_rfl⟩
  have hc : Continuous (Function.uncurry (fun (x : NativeReportSpace) (y : NativePurePolicy 0) => nativeReportLoss (coordModel x) y)) :=
    coord_joint_loss_continuous
  have hcompact : IsCompact (univ : Set (NativePurePolicy 0)) := by
    change IsCompact (univ : Set NativeReportSpace)
    exact isCompact_univ
  have h := continuous_parametric_integral_of_continuous (μ:=(μ : Measure (NativePurePolicy 0))) hc hcompact
  have he : (fun x : NativeReportSpace => ∫ y in (univ : Set (NativePurePolicy 0)),
      nativeReportLoss (coordModel x) y ∂(μ : Measure (NativePurePolicy 0))) = coordNoReadRisk μ := by
    funext x
    exact setIntegral_univ
  rw [← he]
  exact h

theorem coordNoReadRisk_eq {lam δ ζ : ℝ} {u : Utility} {K : Set Model} (hlam : 0 ≤ lam)
    (w : World lam δ ζ u K) (μ : NativePolicy 0) :
    coordNoReadRisk μ (actualCoord hlam w).1=nativeExpectedRisk w 0 μ := by
  unfold coordNoReadRisk actualCoord nativeExpectedRisk nativeFullRisk
  simp only [coordModel_modelCoord,fullRisk]

#print axioms coordModel_modelCoord
#print axioms continuous_coordScore
#print axioms continuous_coordQueryScore
#print axioms actualCoord_mem
#print axioms continuous_coordRegret
#print axioms coordLegal_compact
#print axioms coord_joint_loss_continuous
#print axioms continuous_coordNoReadRisk
#print axioms coordNoReadRisk_eq
end
end O35Formal
open Set MeasureTheory Topology
namespace O35Formal
noncomputable section

theorem finite_positive_min {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ e : ℝ, 0 < e ∧ ∀ i ∈ s,e ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a s ha ih =>
    obtain ⟨e,he,hbound⟩ := ih
    refine ⟨min e (r a),lt_min he (hr a),?_⟩
    intro i hi
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hbound i hi)

/-- A compact set of bad states, each separated from a fixed table by some
coordinate, admits finitely many coordinates with a common positive margin. -/
theorem compact_finite_coordinate_separation {X Q : Type*} [TopologicalSpace X]
    (B : Set X) (hB : IsCompact B) (f : Q → X → ℝ)
    (hf : ∀ q, Continuous (f q))
    (hsep : ∀ x ∈ B, ∃ q, 0 < f q x) :
    ∃ S : Finset Q, ∃ e : ℝ, 0 < e ∧ ∀ x ∈ B, ∃ q ∈ S,e < f q x := by
  classical
  let I := Q × {r : ℝ // 0 < r}
  let U : I → Set X := fun i => {x | (i.2 : ℝ) < f i.1 x}
  have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_lt continuous_const (hf i.1)
  have hcov : B ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨q,hq⟩ := hsep x hx
    exact mem_iUnion.2 ⟨(q,⟨f q x/2,by linarith⟩),by dsimp [U]; linarith⟩
  obtain ⟨T,hT⟩ := hB.elim_finite_subcover U hUo hcov
  obtain ⟨e,he,heT⟩ := finite_positive_min T (fun i => i.2) (fun i => i.2.2)
  refine ⟨T.image Prod.fst,e,he,?_⟩
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.1 (hT hx)
  exact ⟨i.1,Finset.mem_image.2 ⟨i,hi,rfl⟩,(heT i hi).trans_lt hxi⟩

/-- Every observed clean table, whether or not any true model realizes it,
has one local no-read policy giving the ambiguity floor on its exact fiber. -/
theorem table_fiber_policy {lam δ ζ : ℝ} {u : Utility} {K : Set Model} (hlam : 0 ≤ lam)
    (p : TableCube) :
    ∃ μ : NativePolicy 0, ∀ x ∈ coordLegal lam δ u K, x.2=p →
      coordNoReadRisk μ x.1 ≤ nativeAmbiguityFloor lam δ u K := by
  obtain ⟨μ,hμ⟩ := native_ambiguity_floor_fiber_upper (ζ:=ζ) (δ:=δ) (u:=u) (K:=K) hlam
    (fun q => (p q:ℝ))
  refine ⟨μ,?_⟩
  intro x hx hp
  let m := coordModel x.1
  have hm : m ∈ nativeFiber lam δ u K (fun q => (p q:ℝ)) := by
    refine ⟨hx.1,hx.2.1,?_⟩
    intro q
    exact ⟨(p q).2.1,(p q).2.2,by rw [← hp]; exact hx.2.2 q⟩
  let w : World lam δ ζ u (nativeFiber lam δ u K (fun q => (p q:ℝ))) :=
    ⟨m,hm,hx.2.1,fun q => (p q:ℝ),fun q => (p q).2,fun q => (hm.2.2 q).2.2⟩
  exact hμ w

theorem table_guard {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : ζ < 1/2)
    (hK : IsCompact {x : NativeReportSpace | coordModel x ∈ K ∧ admissible lam (coordModel x)})
    (d : ℝ) (hd : 0 < d) (p : TableCube) :
    ∃ μ : NativePolicy 0, ∃ S : Finset Query, ∃ e : ℝ, 0 < e ∧
      ∀ x ∈ coordLegal lam δ u K,
        (∀ q ∈ S, |corrupt ζ (x.2 q)-corrupt ζ (p q)| ≤ e) →
        coordNoReadRisk μ x.1 < nativeAmbiguityFloor lam δ u K+d := by
  let F := nativeAmbiguityFloor lam δ u K
  obtain ⟨μ,hμ⟩ := table_fiber_policy (ζ:=ζ) (δ:=δ) (u:=u) (K:=K) hlam p
  let B := coordLegal lam δ u K ∩ {x : CoordWorld | F+d ≤ coordNoReadRisk μ x.1}
  have hB : IsCompact B :=
    (coordLegal_compact lam δ u K hK).inter_right
      (isClosed_le continuous_const ((continuous_coordNoReadRisk μ).comp continuous_fst))
  let f := fun q (x : CoordWorld) => |corrupt ζ (x.2 q)-corrupt ζ (p q)|
  have hc : ∀ q,Continuous (f q) := fun q => ((continuous_observedCoord ζ q).sub continuous_const).abs
  have hsep : ∀ x ∈ B, ∃ q, 0 < f q x := by
    intro x hx
    by_contra! hn
    have hp : x.2=p := by
      funext q
      apply Subtype.ext
      have hzero : f q x=0 := le_antisymm (hn q) (abs_nonneg _)
      have he := abs_eq_zero.mp hzero
      unfold corrupt at he
      have hpos : 0 < 1-2*ζ := by linarith
      nlinarith
    exact (not_lt_of_ge hx.2) (lt_of_le_of_lt (hμ x hx.1 hp) (by linarith))
  obtain ⟨S,e,he,hsep⟩ := compact_finite_coordinate_separation B hB f hc hsep
  refine ⟨μ,S,e,he,?_⟩
  intro x hx hclose
  by_contra! hn
  obtain ⟨q,hq,hbad⟩ := hsep x ⟨hx,hn⟩
  exact (not_lt_of_ge (hclose q hq)) hbad

/-- A single finite public panel and a single observable selector work over
the entire compact locus, taking the exact floor plus an arbitrarily small
positive slack. The selector takes only the empirical panel means. -/
theorem native_finite_panel_decoder {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : ζ < 1/2)
    (hK : IsCompact {x : NativeReportSpace | coordModel x ∈ K ∧ admissible lam (coordModel x)})
    (d : ℝ) (hd : 0 < d) :
    ∃ S : Finset Query, ∃ e : ℝ, 0 < e ∧ ∃ decode : (Query → ℝ) → NativePolicy 0,
      ∀ w : World lam δ ζ u K, ∀ est : Query → ℝ,
        (∀ q ∈ S, |est q-w.observed q| ≤ e) →
          nativeExpectedRisk w 0 (decode est) < nativeAmbiguityFloor lam δ u K+d := by
  classical
  have hguard : ∀ p : TableCube, ∃ μ : NativePolicy 0, ∃ S : Finset Query, ∃ e : ℝ, 0 < e ∧
      ∀ x ∈ coordLegal lam δ u K,
        (∀ q ∈ S, |corrupt ζ (x.2 q)-corrupt ζ (p q)| ≤ e) →
        coordNoReadRisk μ x.1 < nativeAmbiguityFloor lam δ u K+d :=
    table_guard hlam hz hK d hd
  choose μ Sq r hr hguard' using hguard
  let U : TableCube → Set TableCube := fun p =>
    ⋂ q ∈ Sq p, {t | |corrupt ζ (t q)-corrupt ζ (p q)| < r p/3}
  have hUo : ∀ p, IsOpen (U p) := by
    intro p
    unfold U
    apply isOpen_biInter_finset
    intro q hq
    apply isOpen_lt _ continuous_const
    have hq : Continuous (fun t : TableCube => (t q : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply q)
    exact ((continuous_const.add (continuous_const.mul hq)).sub continuous_const).abs
  have hc : (univ : Set TableCube) ⊆ ⋃ p, U p := by
    intro t _
    apply mem_iUnion.2
    refine ⟨t,?_⟩
    simp only [U,mem_iInter,mem_setOf_eq,sub_self,abs_zero]
    intro q hq
    exact div_pos (hr t) (by norm_num)
  obtain ⟨T,hT⟩ := (isCompact_univ : IsCompact (univ : Set TableCube)).elim_finite_subcover U hUo hc
  obtain ⟨e,he,hmin⟩ := finite_positive_min T (fun p => r p/3) (fun p => div_pos (hr p) (by norm_num))
  let S := T.biUnion Sq
  let eligible (est : Query → ℝ) (p : TableCube) : Prop :=
    p ∈ T ∧ ∀ q ∈ Sq p, |est q-corrupt ζ (p q)| ≤ 2*r p/3
  let defaultP : TableCube := fun _ => ⟨0,by norm_num⟩
  let decode := fun est => μ (if h : ∃ p,eligible est p then Classical.choose h else defaultP)
  refine ⟨S,e,he,decode,?_⟩
  intro w est hest
  let x := actualCoord hlam w
  have hx := actualCoord_mem hlam w
  obtain ⟨p,hpT,hpU⟩ := mem_iUnion₂.1 (hT (mem_univ x.2))
  have hpex : eligible est p := by
    refine ⟨hpT,?_⟩
    intro q hq
    have hqS : q ∈ S := Finset.mem_biUnion.2 ⟨p,hpT,hq⟩
    have hnear := hest q hqS
    have hU : |corrupt ζ (x.2 q)-corrupt ζ (p q)| < r p/3 := mem_iInter₂.1 hpU q hq
    have heq : corrupt ζ (x.2 q)=w.observed q := rfl
    rw [heq] at hU
    calc
      |est q-corrupt ζ (p q)| = |(est q-w.observed q)+(w.observed q-corrupt ζ (p q))| := by congr 1; ring
      _ ≤ |est q-w.observed q|+|w.observed q-corrupt ζ (p q)| := abs_add_le _ _
      _ ≤ 2*r p/3 := by linarith [hmin p hpT]
  have hex : ∃ p,eligible est p := ⟨p,hpex⟩
  let p' := Classical.choose hex
  have hp' : eligible est p' := Classical.choose_spec hex
  have htrue : ∀ q ∈ Sq p', |corrupt ζ (x.2 q)-corrupt ζ (p' q)| ≤ r p' := by
    intro q hq
    have hqS : q ∈ S := Finset.mem_biUnion.2 ⟨p',hp'.1,hq⟩
    have hnear := hest q hqS
    have h0 := hp'.2 q hq
    have heq : corrupt ζ (x.2 q)=w.observed q := rfl
    rw [heq]
    calc
      |w.observed q-corrupt ζ (p' q)| = |(w.observed q-est q)+(est q-corrupt ζ (p' q))| := by congr 1; ring
      _ ≤ |w.observed q-est q|+|est q-corrupt ζ (p' q)| := abs_add_le _ _
      _ ≤ r p' := by rw [abs_sub_comm (w.observed q) (est q)]; linarith [hmin p' hp'.1]
  have hh := hguard' p' x hx htrue
  rw [show coordNoReadRisk (μ p') x.1=nativeExpectedRisk w 0 (μ p') from coordNoReadRisk_eq hlam w (μ p')] at hh
  simpa [decode,dif_pos hex,p'] using hh

#print axioms finite_positive_min
#print axioms compact_finite_coordinate_separation
#print axioms table_fiber_policy
#print axioms table_guard
#print axioms native_finite_panel_decoder
end
end O35Formal
