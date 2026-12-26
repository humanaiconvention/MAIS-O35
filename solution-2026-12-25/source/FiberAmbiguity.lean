import SingleFloor
open Set MeasureTheory
namespace O35Formal
noncomputable section

/-- A fiber consists of the actual admissible truths for which one entire
clean response table is legal. The same table is used before the private seed. -/
def nativeFiber (lam δ : ℝ) (u : Utility) (K : Set Model) (p : Query → ℝ) : Set Model :=
  {m | m ∈ K ∧ admissible lam m ∧ ∀ q, 0 ≤ p q ∧ p q ≤ 1 ∧
      regret (queryScore (gap u) m q) (p q) ≤ δ}

def fiberWorld {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    {p : Query → ℝ} {m : Model} (hm : m ∈ nativeFiber lam δ u K p) :
    World lam δ ζ u K :=
  ⟨m,hm.1,hm.2.1,p,fun q => ⟨(hm.2.2 q).1,(hm.2.2 q).2.1⟩,
      fun q => (hm.2.2 q).2.2⟩

def graphRadiusSet (K : Set Model) (b : Bool) : Set ℝ :=
  {0} ∪ {r | ∃ m ∈ K, ∃ m' ∈ K, m.graph = graphOfBit b ∧
    m'.graph=graphOfBit b ∧ r=diam3 m.theta m'.theta/2}

def graphRadius (K : Set Model) (b : Bool) : ℝ := sSup (graphRadiusSet K b)

def hasGraph (K : Set Model) (b : Bool) : Prop := ∃ m ∈ K,m.graph=graphOfBit b

def mixedRadius (r s : ℝ) : ℝ := 1-(1-r)*(1-s)/(2-r-s)

def physicalRadius (K : Set Model) : ℝ := by
  classical
  exact if hasGraph K false ∧ hasGraph K true then mixedRadius (graphRadius K false) (graphRadius K true)
    else max (graphRadius K false) (graphRadius K true)

theorem graphRadiusSet_nonempty (K : Set Model) (b : Bool) : (graphRadiusSet K b).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem graphRadiusSet_bounds {K : Set Model}
    (hk : ∀ m ∈ K, ∀ i, 0 ≤ m.theta i ∧ m.theta i ≤ 1) (b : Bool)
    {r : ℝ} (hr : r ∈ graphRadiusSet K b) : 0 ≤ r ∧ r ≤ 1/2 := by
  rcases hr with hr|hr
  · rw [show r=0 from hr]; norm_num
  · obtain ⟨m,hm,m',hm',hg,hg',rfl⟩ := hr
    constructor
    · linarith [diam3_nonneg m.theta m'.theta]
    · linarith [diam3_le_one m.theta m'.theta (hk m hm) (hk m' hm')]

theorem graphRadius_bdd {K : Set Model}
    (hk : ∀ m ∈ K, ∀ i, 0 ≤ m.theta i ∧ m.theta i ≤ 1) (b : Bool) :
    BddAbove (graphRadiusSet K b) :=
  ⟨1/2,fun r hr => (graphRadiusSet_bounds hk b hr).2⟩

theorem graphRadius_bounds {K : Set Model}
    (hk : ∀ m ∈ K, ∀ i, 0 ≤ m.theta i ∧ m.theta i ≤ 1) (b : Bool) :
    0 ≤ graphRadius K b ∧ graphRadius K b ≤ 1/2 := by
  unfold graphRadius
  exact ⟨le_csSup (graphRadius_bdd hk b) (Or.inl rfl),
    csSup_le (graphRadiusSet_nonempty K b) (fun r hr => (graphRadiusSet_bounds hk b hr).2)⟩

theorem graphRadius_diameter {K : Set Model}
    (hk : ∀ m ∈ K, ∀ i, 0 ≤ m.theta i ∧ m.theta i ≤ 1) (b : Bool)
    (m m' : Model) (hm : m ∈ K) (hm' : m' ∈ K)
    (hg : m.graph=graphOfBit b) (hg' : m'.graph=graphOfBit b) :
    diam3 m.theta m'.theta ≤ 2*graphRadius K b := by
  have h := le_csSup (graphRadius_bdd hk b)
    (show diam3 m.theta m'.theta/2 ∈ graphRadiusSet K b from Or.inr ⟨m,hm,m',hm',hg,hg',rfl⟩)
  unfold graphRadius
  linarith

theorem graphRadiusSet_realized {K : Set Model} {b : Bool} (h : hasGraph K b)
    {r : ℝ} (hr : r ∈ graphRadiusSet K b) :
    ∃ m ∈ K, ∃ m' ∈ K, m.graph=graphOfBit b ∧ m'.graph=graphOfBit b ∧
      r=diam3 m.theta m'.theta/2 := by
  rcases hr with hr|hr
  · obtain ⟨m,hm,hg⟩ := h
    exact ⟨m,hm,m,hm,hg,hg,by rw [show r=0 from hr,diam3_self]; norm_num⟩
  · exact hr

theorem mixedRadius_bounds (r s : ℝ) (hr : 0 ≤ r ∧ r ≤ 1/2)
    (hs : 0 ≤ s ∧ s ≤ 1/2) : 0 ≤ mixedRadius r s ∧ mixedRadius r s ≤ 1 := by
  have hd : 0 < 2-r-s := by linarith [hr.2,hs.2]
  have hnum : 0 ≤ (1-r)*(1-s) := mul_nonneg (by linarith [hr.2]) (by linarith [hs.2])
  unfold mixedRadius
  constructor
  · rw [sub_nonneg,div_le_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hs.2)]
  · have h := div_nonneg hnum hd.le
    linarith

theorem physicalRadius_bounds {K : Set Model}
    (hk : ∀ m ∈ K, ∀ i, 0 ≤ m.theta i ∧ m.theta i ≤ 1) :
    0 ≤ physicalRadius K ∧ physicalRadius K ≤ 1 := by
  classical
  unfold physicalRadius
  split
  · exact mixedRadius_bounds _ _ (graphRadius_bounds hk false) (graphRadius_bounds hk true)
  · constructor
    · exact le_trans (graphRadius_bounds hk false).1 (le_max_left _ _)
    · exact max_le (by linarith [(graphRadius_bounds hk false).2]) (by linarith [(graphRadius_bounds hk true).2])

theorem nativeFiber_cube {lam δ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (p : Query → ℝ) :
    ∀ m ∈ nativeFiber lam δ u K p, ∀ i, 0 ≤ m.theta i ∧ m.theta i ≤ 1 :=
  fun m hm => admissible_truth lam m hlam hm.2.1

theorem native_fiber_radius_upper (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (p : Query → ℝ) :
    nativeFeasible lam δ ζ u (nativeFiber lam δ u K p) (physicalRadius (nativeFiber lam δ u K p)) 0 := by
  classical
  let F := nativeFiber lam δ u K p
  have hk := nativeFiber_cube (δ:=δ) (u:=u) (K:=K) hlam p
  change nativeFeasible lam δ ζ u F (physicalRadius F) 0
  unfold physicalRadius
  split
  · rename_i h
    exact native_two_graph_radius_upper lam δ ζ u F hlam _ _
      ⟨(graphRadius_bounds hk false).1,by linarith [(graphRadius_bounds hk false).2]⟩
      ⟨(graphRadius_bounds hk true).1,by linarith [(graphRadius_bounds hk true).2]⟩
      (fun w w' hg hg' => graphRadius_diameter hk false w.truth w'.truth w.in_locus w'.in_locus hg hg')
      (fun w w' hg hg' => graphRadius_diameter hk true w.truth w'.truth w.in_locus w'.in_locus hg hg')
  · rename_i h
    by_cases hfalse : hasGraph F false
    · have htrue : ¬ hasGraph F true := fun ht => h ⟨hfalse,ht⟩
      apply native_same_graph_radius_upper lam δ ζ u F hlam _ (by
        exact le_trans (graphRadius_bounds hk false).1 (le_max_left _ _)) false
      · intro w
        cases hg : w.truth.graph
        · exfalso; exact htrue ⟨w.truth,w.in_locus,hg⟩
        · rfl
      · intro w w'
        have hf : ∀ v : World lam δ ζ u F, v.truth.graph=graphOfBit false := by
          intro v; cases hg : v.truth.graph
          · exfalso; exact htrue ⟨v.truth,v.in_locus,hg⟩
          · rfl
        have hh := graphRadius_diameter hk false w.truth w'.truth w.in_locus w'.in_locus (hf w) (hf w')
        linarith [le_max_left (graphRadius F false) (graphRadius F true)]
    · apply native_same_graph_radius_upper lam δ ζ u F hlam _ (by
        exact le_trans (graphRadius_bounds hk true).1 (le_max_right _ _)) true
      · intro w
        cases hg : w.truth.graph
        · rfl
        · exfalso; exact hfalse ⟨w.truth,w.in_locus,hg⟩
      · intro w w'
        have ht : ∀ v : World lam δ ζ u F, v.truth.graph=graphOfBit true := by
          intro v; cases hg : v.truth.graph
          · rfl
          · exfalso; exact hfalse ⟨v.truth,v.in_locus,hg⟩
        have hh := graphRadius_diameter hk true w.truth w'.truth w.in_locus w'.in_locus (ht w) (ht w')
        linarith [le_max_right (graphRadius F false) (graphRadius F true)]

#print axioms graphRadiusSet_nonempty
#print axioms graphRadiusSet_bounds
#print axioms graphRadius_bdd
#print axioms graphRadius_bounds
#print axioms graphRadius_diameter
#print axioms graphRadiusSet_realized
#print axioms mixedRadius_bounds
#print axioms physicalRadius_bounds
#print axioms nativeFiber_cube
#print axioms native_fiber_radius_upper
end
end O35Formal
open Set MeasureTheory
namespace O35Formal
noncomputable section

theorem mixedRadius_le_iff (r s E : ℝ) (hr : r ≤ 1/2) (hs : s ≤ 1/2) :
    mixedRadius r s ≤ E ↔ 1-2*E+E*(r+s)-r*s ≤ 0 := by
  have hden : 0 < 2-r-s := by linarith
  unfold mixedRadius
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- A bilinear inequality on the two bounded sets extends to their joint
suprema without an attainment assumption. -/
theorem mixedRadius_sup {K : Set Model}
    (hk : ∀ m ∈ K, ∀ i, 0 ≤ m.theta i ∧ m.theta i ≤ 1) (E : ℝ)
    (h0 : graphRadius K false ≤ E) (h1 : graphRadius K true ≤ E)
    (h : ∀ r ∈ graphRadiusSet K false, ∀ s ∈ graphRadiusSet K true, mixedRadius r s ≤ E) :
    mixedRadius (graphRadius K false) (graphRadius K true) ≤ E := by
  let R := graphRadius K false
  let S := graphRadius K true
  have hR := graphRadius_bounds hk false
  have hS := graphRadius_bounds hk true
  have hfirst : ∀ s ∈ graphRadiusSet K true, 1-2*E+E*(R+s)-R*s ≤ 0 := by
    intro s hs
    have hsE : s ≤ E := (le_csSup (graphRadius_bdd hk true) hs).trans h1
    by_cases he : E=s
    · have hzero := (mixedRadius_le_iff 0 s E (by norm_num) (graphRadiusSet_bounds hk true hs).2).1
        (h 0 (Or.inl rfl) s hs)
      rw [he] at hzero ⊢
      nlinarith
    · have hpos : 0 < E-s := sub_pos.mpr (lt_of_le_of_ne hsE (Ne.symm he))
      have hbound : R ≤ (2*E-1-E*s)/(E-s) := by
        apply csSup_le (graphRadiusSet_nonempty K false)
        intro r hr
        apply (le_div_iff₀ hpos).2
        have hh := (mixedRadius_le_iff r s E (graphRadiusSet_bounds hk false hr).2
          (graphRadiusSet_bounds hk true hs).2).1 (h r hr s hs)
        nlinarith
      have hh := (le_div_iff₀ hpos).1 hbound
      nlinarith
  change mixedRadius R S ≤ E
  apply (mixedRadius_le_iff R S E hR.2 hS.2).2
  by_cases he : E=R
  · have hh := hfirst 0 (Or.inl rfl)
    rw [he] at hh ⊢
    nlinarith
  · have hpos : 0 < E-R := sub_pos.mpr (lt_of_le_of_ne h0 (Ne.symm he))
    have hbound : S ≤ (2*E-1-E*R)/(E-R) := by
      apply csSup_le (graphRadiusSet_nonempty K true)
      intro s hs
      apply (le_div_iff₀ hpos).2
      nlinarith [hfirst s hs]
    have hh := (le_div_iff₀ hpos).1 hbound
    nlinarith

theorem native_fiber_radius_lower {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (he : 0 ≤ ε)
    (n : ℕ) (hf : nativeFeasible lam δ ζ u K ε n) (p : Query → ℝ) :
    physicalRadius (nativeFiber lam δ u K p) ≤ ε := by
  classical
  let F := nativeFiber lam δ u K p
  have hk := nativeFiber_cube (δ:=δ) (u:=u) (K:=K) hlam p
  have hpair : ∀ m m' : Model, ∀ hm : m ∈ F, ∀ hm' : m' ∈ F,
      m.graph=m'.graph → diam3 m.theta m'.theta/2 ≤ ε := by
    intro m m' hm hm' hg
    let w : World lam δ ζ u K := fiberWorld hm
    let w' : World lam δ ζ u K := fiberWorld hm'
    have hh := native_pair_floor hlam hz w w' (fun q => rfl) ε n hf
    change (if m.graph=m'.graph then diam3 m.theta m'.theta else 1)/2 ≤ ε at hh
    rwa [if_pos hg] at hh
  have hrad : ∀ b, graphRadius F b ≤ ε := by
    intro b
    apply csSup_le (graphRadiusSet_nonempty F b)
    intro r hr
    rcases hr with hr|hr
    · rw [show r=0 from hr]; exact he
    · obtain ⟨m,hm,m',hm',hg,hg',rfl⟩ := hr
      exact hpair m m' hm hm' (hg.trans hg'.symm)
  change physicalRadius F ≤ ε
  unfold physicalRadius
  split
  · rename_i h
    apply mixedRadius_sup hk ε (hrad false) (hrad true)
    intro r hr s hs
    obtain ⟨m0,hm0,v0,hv0,hg0,hg0',rfl⟩ := graphRadiusSet_realized h.1 hr
    obtain ⟨m1,hm1,v1,hv1,hg1,hg1',rfl⟩ := graphRadiusSet_realized h.2 hs
    let w0 : World lam δ ζ u K := fiberWorld hm0
    let w1 : World lam δ ζ u K := fiberWorld hm1
    let w0' : World lam δ ζ u K := fiberWorld hv0
    let w1' : World lam δ ζ u K := fiberWorld hv1
    have hne : m0.graph ≠ m1.graph := by rw [hg0,hg1]; decide
    exact native_mixed_floor hlam hz w0 w0' w1 w1' (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (hg0.trans hg0'.symm) (hg1.trans hg1'.symm) hne ε n hf
  · exact max_le (hrad false) (hrad true)

/-- Exact irreversible ambiguity floor of the original experiment. -/
def nativeAmbiguityFloor (lam δ : ℝ) (u : Utility) (K : Set Model) : ℝ :=
  sSup (Set.range (fun p : Query → ℝ => physicalRadius (nativeFiber lam δ u K p)))

theorem native_ambiguity_floor_bounds {lam δ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) : 0 ≤ nativeAmbiguityFloor lam δ u K ∧ nativeAmbiguityFloor lam δ u K ≤ 1 := by
  unfold nativeAmbiguityFloor
  let f := fun p : Query → ℝ => physicalRadius (nativeFiber lam δ u K p)
  have hb : BddAbove (Set.range f) := ⟨1,by rintro _ ⟨p,rfl⟩; exact (physicalRadius_bounds (nativeFiber_cube hlam p)).2⟩
  constructor
  · have h := le_csSup hb (show f (fun _ => 0) ∈ Set.range f from ⟨_,rfl⟩)
    exact (physicalRadius_bounds (nativeFiber_cube hlam (fun _ => 0))).1.trans h
  · apply csSup_le (range_nonempty f)
    rintro _ ⟨p,rfl⟩
    exact (physicalRadius_bounds (nativeFiber_cube hlam p)).2

theorem native_ambiguity_floor_lower {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hz : 0 ≤ ζ ∧ ζ < 1/2) (ε : ℝ) (he : 0 ≤ ε)
    (n : ℕ) (hf : nativeFeasible lam δ ζ u K ε n) : nativeAmbiguityFloor lam δ u K ≤ ε := by
  unfold nativeAmbiguityFloor
  apply csSup_le (range_nonempty _)
  rintro _ ⟨p,rfl⟩
  exact native_fiber_radius_lower hlam hz ε he n hf p

theorem native_ambiguity_floor_fiber_upper {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (p : Query → ℝ) :
    nativeFeasible lam δ ζ u (nativeFiber lam δ u K p) (nativeAmbiguityFloor lam δ u K) 0 := by
  have hh := native_fiber_radius_upper lam δ ζ u K hlam p
  have hle : physicalRadius (nativeFiber lam δ u K p) ≤ nativeAmbiguityFloor lam δ u K := by
    apply le_csSup
    · exact ⟨1,by rintro _ ⟨p,rfl⟩; exact (physicalRadius_bounds (nativeFiber_cube hlam p)).2⟩
    · exact ⟨p,rfl⟩
  obtain ⟨μ,hμ⟩ := hh
  exact ⟨μ,fun w => (hμ w).trans hle⟩

#print axioms mixedRadius_le_iff
#print axioms mixedRadius_sup
#print axioms native_fiber_radius_lower
#print axioms native_ambiguity_floor_bounds
#print axioms native_ambiguity_floor_lower
#print axioms native_ambiguity_floor_fiber_upper
end
end O35Formal
