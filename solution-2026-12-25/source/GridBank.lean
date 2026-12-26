import GridTransfer
open Set Metric Finset
namespace O35Formal
noncomputable section

theorem finite_actual_net {A X : Type*} [PseudoMetricSpace X] (f : A → X)
    (hf : TotallyBounded (Set.range f)) (e : ℝ) (he : 0 < e) :
    ∃ S : Finset A, ∀ a,∃ a' ∈ S,dist (f a) (f a') < e := by
  classical
  by_cases hA : Nonempty A
  · obtain ⟨T,hT,hcover⟩ := Metric.totallyBounded_iff.1 hf (e/2) (by positivity)
    let rep := fun x : X => if h : ∃ a,dist (f a) x < e/2 then Classical.choose h else Classical.choice hA
    refine ⟨hT.toFinset.image rep,?_⟩
    intro a
    obtain ⟨x,hx,hax⟩ := mem_iUnion₂.1 (hcover (mem_range_self a))
    have ha : dist (f a) x < e/2 := hax
    have hex : ∃ a,dist (f a) x < e/2 := ⟨a,ha⟩
    have hr : dist (f (rep x)) x < e/2 := by simpa [rep,hex] using Classical.choose_spec hex
    refine ⟨rep x,Finset.mem_image.2 ⟨x,by simpa using hx,rfl⟩,?_⟩
    have hh := dist_triangle (f a) x (f (rep x))
    rw [dist_comm x (f (rep x))] at hh
    linarith
  · exact ⟨∅,fun a => (hA ⟨a⟩).elim⟩

theorem query_weight_le_one (q : Query) (i j : Fin 4) : (q.w i j:ℝ) ≤ 1 := by
  have h0 := Finset.single_le_sum (f:=fun j => (q.w i j:ℝ))
      (fun j _ => query_weight_nonneg q i j) (Finset.mem_univ j)
  have h1 := Finset.single_le_sum (f:=fun i => ∑ j, (q.w i j:ℝ))
      (fun i _ => Finset.sum_nonneg (fun j _ => query_weight_nonneg q i j)) (Finset.mem_univ i)
  rw [query_weight_sum q] at h1
  exact h0.trans h1

def queryCube (q : Query) : Fin 4 × Fin 4 → Icc (0:ℝ) 1 :=
  fun i => ⟨q.w i.1 i.2,query_weight_nonneg q i.1 i.2,query_weight_le_one q i.1 i.2⟩

def queryL1 (q q' : Query) : ℝ :=
  ∑ i,∑ j, |(q.w i j:ℝ)-(q'.w i j:ℝ)|

theorem query_finite_net (h : ℝ) (hh : 0 < h) :
    ∃ S : Finset Query,∀ q,∃ q' ∈ S,queryL1 q q' ≤ h := by
  have htb : TotallyBounded (Set.range queryCube) :=
    (isCompact_univ : IsCompact (univ : Set (Fin 4 × Fin 4 → Icc (0:ℝ) 1))).totallyBounded.subset (subset_univ _)
  obtain ⟨S,hS⟩ := finite_actual_net queryCube htb (h/16) (by positivity)
  refine ⟨S,?_⟩
  intro q
  obtain ⟨q',hq',hd⟩ := hS q
  refine ⟨q',hq',?_⟩
  have hcoord : ∀ i j : Fin 4, |(q.w i j:ℝ)-(q'.w i j:ℝ)| ≤ h/16 := by
    intro i j
    have h' := (dist_pi_lt_iff (by positivity : 0 < h/16)).1 hd (i,j)
    exact h'.le
  unfold queryL1
  calc
    _ ≤ ∑ _ : Fin 4,∑ _ : Fin 4,h/16 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcoord i j))
    _ = h := by simp; ring

theorem queryScore_query_lipschitz (g : Fin 2 → Fin 2 → ℝ) (m : Model) (q q' : Query)
    (hm : physicalTruth m) (hg : ∀ x y,-1 ≤ g x y ∧ g x y ≤ 1) :
    |queryScore g m q-queryScore g m q'| ≤ queryL1 q q' := by
  unfold queryScore queryL1
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |(∑ j,(q.w i j:ℝ)*score g m i j)-(∑ j,(q'.w i j:ℝ)*score g m i j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(q.w i j:ℝ)-(q'.w i j:ℝ)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      have he : (q.w i j:ℝ)*score g m i j-(q'.w i j:ℝ)*score g m i j =
          ((q.w i j:ℝ)-(q'.w i j:ℝ))*score g m i j := by ring
      rw [he,abs_mul]
      have hscore := abs_le.mpr (native_score_bounds g m i j hm hg)
      nlinarith [abs_nonneg ((q.w i j:ℝ)-(q'.w i j:ℝ))]

abbrev GoodTruth (lam : ℝ) (K : Set Model) := {m : Model // m ∈ K ∧ admissible lam m}
abbrev GraphTruth (lam : ℝ) (K : Set Model) (b : Bool) := {m : GoodTruth lam K // m.val.graph=graphOfBit b}

def graphTruthCube (lam : ℝ) (K : Set Model) (hlam : 0 ≤ lam) (b : Bool) (m : GraphTruth lam K b) :
    Fin 3 → Icc (0:ℝ) 1 := fun i => ⟨m.val.val.theta i,admissible_truth lam m.val.val hlam m.val.property.2 i⟩

theorem truth_finite_net (lam : ℝ) (K : Set Model) (hlam : 0 ≤ lam)
    (η : ℝ) (hη : 0 < η) :
    ∃ T : Finset (GoodTruth lam K),∀ m : GoodTruth lam K,∃ m' ∈ T,
      m.val.graph=m'.val.graph ∧ ∀ i,|m.val.theta i-m'.val.theta i| ≤ η := by
  classical
  have htb : ∀ b, TotallyBounded (range (graphTruthCube lam K hlam b)) := fun b =>
    (isCompact_univ : IsCompact (univ : Set (Fin 3 → Icc (0:ℝ) 1))).totallyBounded.subset (subset_univ _)
  obtain ⟨T0,hT0⟩ := finite_actual_net (graphTruthCube lam K hlam false) (htb false) η hη
  obtain ⟨T1,hT1⟩ := finite_actual_net (graphTruthCube lam K hlam true) (htb true) η hη
  refine ⟨T0.image Subtype.val ∪ T1.image Subtype.val,?_⟩
  intro m
  cases hg : m.val.graph with
  | xy =>
    let a : GraphTruth lam K true := ⟨m,hg⟩
    obtain ⟨a',ha',hd⟩ := hT1 a
    refine ⟨a'.val,Finset.mem_union_right _ (Finset.mem_image.2 ⟨a',ha',rfl⟩),a'.property.symm,?_⟩
    intro i
    exact ((dist_pi_lt_iff hη).1 hd i).le
  | yx =>
    let a : GraphTruth lam K false := ⟨m,hg⟩
    obtain ⟨a',ha',hd⟩ := hT0 a
    refine ⟨a'.val,Finset.mem_union_left _ (Finset.mem_image.2 ⟨a',ha',rfl⟩),a'.property.symm,?_⟩
    intro i
    exact ((dist_pi_lt_iff hη).1 hd i).le

theorem project_id (l u p : ℝ) (hp : l ≤ p ∧ p ≤ u) : project l u p=p := by
  unfold project
  rw [min_eq_right hp.2,max_eq_right hp.1]

theorem project_lipschitz_to_legal (l u p x : ℝ) (hp : l ≤ p ∧ p ≤ u) :
    |project l u x-p|≤|x-p| := by
  unfold project
  rcases le_total x l with hl|hl
  · rw [min_eq_right (hl.trans (hp.1.trans hp.2)),max_eq_left hl,abs_of_nonpos (sub_nonpos.mpr hp.1),
      abs_of_nonpos (sub_nonpos.mpr (hl.trans hp.1))]
    linarith
  · rcases le_total x u with hu|hu
    · rw [min_eq_right hu,max_eq_right hl]
    · rw [min_eq_left hu,max_eq_right (hp.1.trans hp.2),abs_of_nonneg (sub_nonneg.mpr hp.2),
        abs_of_nonneg (sub_nonneg.mpr (hp.2.trans hu))]
      linarith

theorem uniform_fraction_net (k : ℕ) (hk : 0 < k) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ∃ i : Fin (k+1), |(i.val:ℝ)/k-p| ≤ 1/(k:ℝ) := by
  let j := ⌊(k:ℝ)*p⌋₊
  have hj : j ≤ k := by
    have h := Nat.floor_le_floor (show (k:ℝ)*p ≤ (k:ℝ) from by nlinarith [hp.2])
    simpa [j] using h
  refine ⟨⟨j,by omega⟩,?_⟩
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h0 : 0 ≤ (k:ℝ)*p := mul_nonneg hk'.le hp.1
  have hl := Nat.floor_le h0
  have hh := Nat.lt_floor_add_one ((k:ℝ)*p)
  change |(j:ℝ)/k-p|≤1/(k:ℝ)
  rw [abs_le]
  constructor
  · have he : (j:ℝ)/k*(k:ℝ)=j := by field_simp
    have hq : p-(j:ℝ)/k ≤ 1/(k:ℝ) := (le_div_iff₀ hk').2 (by
      rw [sub_mul,he]; linarith [show (k:ℝ)*p < (j:ℝ)+1 from hh, mul_comm p (k:ℝ)])
    linarith
  · have he : (j:ℝ)/k*(k:ℝ)=j := by field_simp
    have hq : (j:ℝ)/k≤p := (div_le_iff₀ hk').2 (by simpa [j,mul_comm] using hl)
    linarith [show 0≤1/(k:ℝ) by positivity]

#print axioms finite_actual_net
#print axioms query_weight_le_one
#print axioms query_finite_net
#print axioms queryScore_query_lipschitz
#print axioms truth_finite_net
#print axioms project_id
#print axioms project_lipschitz_to_legal
#print axioms uniform_fraction_net
end
end O35Formal
open Set Finset
namespace O35Formal
noncomputable section

def cleanLo (δ : ℝ) (u : Utility) (m : Model) (q : Query) := lo δ (queryScore (gap u) m q)
def cleanHi (δ : ℝ) (u : Utility) (m : Model) (q : Query) := hi δ (queryScore (gap u) m q)

theorem clean_project_legal (δ : ℝ) (u : Utility) (m : Model) (q : Query)
    (hδ : 0 ≤ δ) (v : ℝ) :
    let p := project (cleanLo δ u m q) (cleanHi δ u m q) v
    (0 ≤ p ∧ p ≤ 1) ∧ regret (queryScore (gap u) m q) p ≤ δ := by
  have h := project_in_interval (cleanLo δ u m q) (cleanHi δ u m q) v
    (lo_le_hi δ _ hδ)
  have h0 := lo_bounds δ (queryScore (gap u) m q) hδ
  have h1 := lo_bounds δ (-queryScore (gap u) m q) hδ
  have hp : 0 ≤ project (cleanLo δ u m q) (cleanHi δ u m q) v ∧
      project (cleanLo δ u m q) (cleanHi δ u m q) v ≤ 1 := by
    constructor
    · exact h0.1.trans h.1
    · have he : cleanHi δ u m q ≤ 1 := by unfold cleanHi hi; linarith [h1.1]
      exact h.2.trans he
  exact ⟨hp,(legal_iff_interval δ _ _ hδ hp).2 h⟩

def gridClean (δ : ℝ) (u : Utility) (m : Model) (q : Query) (k : ℕ) (i : Fin (k+1)) : ℝ :=
  project (cleanLo δ u m q) (cleanHi δ u m q) ((i.val:ℝ)/k)

theorem gridClean_approx (δ : ℝ) (u : Utility) (m : Model) (q : Query)
    (hδ : 0 ≤ δ) (k : ℕ) (hk : 0 < k) (p : ℝ)
    (hp : cleanLo δ u m q ≤ p ∧ p ≤ cleanHi δ u m q) :
    ∃ i : Fin (k+1),|gridClean δ u m q k i-p| ≤ 1/(k:ℝ) := by
  have h0 := lo_bounds δ (queryScore (gap u) m q) hδ
  have h1 := lo_bounds δ (-queryScore (gap u) m q) hδ
  have hp' : 0 ≤ p ∧ p ≤ 1 := ⟨h0.1.trans hp.1,hp.2.trans (by unfold cleanHi hi; linarith [h1.1])⟩
  obtain ⟨i,hi⟩ := uniform_fraction_net k hk p hp'
  exact ⟨i,(project_lipschitz_to_legal _ _ _ _ hp).trans hi⟩

def completeGridWorld {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hδ : 0 ≤ δ) {S : Finset Query} (j : Query → ↥S)
    (m : GoodTruth lam K) (k : ℕ) (r : ↥S → Fin (k+1)) : World lam δ ζ u K where
  truth := m.val
  in_locus := m.property.1
  margin := m.property.2
  clean := fun q => project (cleanLo δ u m.val q) (cleanHi δ u m.val q)
    (gridClean δ u m.val (j q).val k (r (j q)))
  probability := fun q => (clean_project_legal δ u m.val q hδ _).1
  legal := fun q => (clean_project_legal δ u m.val q hδ _).2

theorem completeGridWorld_on_grid {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hδ : 0 ≤ δ) {S : Finset Query} (j : Query → ↥S)
    (hj : ∀ q (hq : q∈S), j q=⟨q,hq⟩)
    (m : GoodTruth lam K) (k : ℕ) (r : ↥S → Fin (k+1)) (q : ↥S) :
    (completeGridWorld (ζ:=ζ) (u:=u) hδ j m k r).clean q.val = gridClean δ u m.val q.val k (r q) := by
  change project (cleanLo δ u m.val q.val) (cleanHi δ u m.val q.val)
    (gridClean δ u m.val (j q.val).val k (r (j q.val))) = gridClean δ u m.val q.val k (r q)
  rw [hj q.val q.property]
  apply project_id
  exact project_in_interval _ _ _ (lo_le_hi δ _ hδ)

theorem completeGridWorld_query_gap {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hδ : 0 < δ) (hz : ζ < 1/2) {S : Finset Query} (j : Query → ↥S)
    (hj : ∀ q (hq : q∈S),j q=⟨q,hq⟩) (m : GoodTruth lam K)
    (k : ℕ) (r : ↥S → Fin (k+1)) (h : ℝ)
    (hscore : ∀ q,|queryScore (gap u) m.val q-queryScore (gap u) m.val (j q).val| ≤ h) :
    ∀ q,|(completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m k r).observed q -
      (completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m k r).observed (j q).val| ≤ (1-2*ζ)*(h/δ) := by
  intro q
  let w := completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m k r
  have heq := completeGridWorld_on_grid (ζ:=ζ) (u:=u) hδ.le j hj m k r (j q)
  have hdist := projection_transfer (cleanLo δ u m.val (j q).val) (cleanHi δ u m.val (j q).val)
    (cleanLo δ u m.val q) (cleanHi δ u m.val q) (gridClean δ u m.val (j q).val k (r (j q))) (h/δ)
    (project_in_interval _ _ _ (lo_le_hi δ _ hδ.le)) (lo_le_hi δ _ hδ.le)
    ((lo_lipschitz δ _ _ hδ).trans (div_le_div_of_nonneg_right (hscore q) hδ.le))
    ((hi_lipschitz δ _ _ hδ).trans (div_le_div_of_nonneg_right (hscore q) hδ.le))
  have hclean : |w.clean q-w.clean (j q).val| ≤ h/δ := by
    change |w.clean q-(completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m k r).clean (j q).val| ≤ _
    rw [heq]
    exact hdist
  have hpositive : 0 ≤ 1-2*ζ := by linarith
  change |w.observed q-w.observed (j q).val| ≤ _
  unfold World.observed corrupt
  rw [show ζ+(1-2*ζ)*w.clean q-(ζ+(1-2*ζ)*w.clean (j q).val) =
      (1-2*ζ)*(w.clean q-w.clean (j q).val) by ring,abs_mul,abs_of_nonneg hpositive]
  exact mul_le_mul_of_nonneg_left hclean hpositive

theorem completeGridWorld_cover {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hz : ζ < 1/2) (hu : utilityAdmissible lam u)
    {S : Finset Query} (j : Query → ↥S) (hj : ∀ q (hq : q∈S),j q=⟨q,hq⟩)
    (m : GoodTruth lam K) (k : ℕ) (hk : 0 < k) (w : World lam δ ζ u K) (η : ℝ) (hη : 0 ≤ η)
    (hg : w.truth.graph=m.val.graph) (hd : ∀ i,|w.truth.theta i-m.val.theta i|≤η) :
    ∃ r : ↥S → Fin (k+1), ∀ q : ↥S,|w.observed q.val-(completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m k r).observed q.val| ≤
      (1-2*ζ)*(4*η/δ+1/(k:ℝ)) := by
  have hp (q : ↥S) : cleanLo δ u w.truth q.val ≤ w.clean q.val ∧ w.clean q.val ≤ cleanHi δ u w.truth q.val :=
    (legal_iff_interval δ _ _ hδ.le (w.probability q.val)).1 (w.legal q.val)
  let pp := fun q : ↥S => project (cleanLo δ u m.val q.val) (cleanHi δ u m.val q.val) (w.clean q.val)
  have hdist (q : ↥S) : |pp q-w.clean q.val|≤4*η/δ := by
    have hs := queryScore_truth_lipschitz (gap u) m.val w.truth q.val
      (admissible_truth lam m.val hlam m.property.2) (admissible_truth lam w.truth hlam w.margin)
      (utility_gap_bounds lam u hu) hg.symm η hη (fun i => by rw [abs_sub_comm]; exact hd i)
    exact projection_transfer _ _ _ _ _ _ (hp q) (lo_le_hi δ _ hδ.le)
      ((lo_lipschitz δ _ _ hδ).trans (div_le_div_of_nonneg_right hs hδ.le))
      ((hi_lipschitz δ _ _ hδ).trans (div_le_div_of_nonneg_right hs hδ.le))
  have happrox : ∀ q : ↥S,∃ i : Fin (k+1),|gridClean δ u m.val q.val k i-pp q|≤1/(k:ℝ) :=
    fun q => gridClean_approx δ u m.val q.val hδ.le k hk (pp q)
      (project_in_interval _ _ _ (lo_le_hi δ _ hδ.le))
  choose r hr using happrox
  refine ⟨r,?_⟩
  intro q
  let w' := completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m k r
  have hclean : |w.clean q.val-w'.clean q.val|≤4*η/δ+1/(k:ℝ) := by
    change |w.clean q.val-(completeGridWorld (ζ:=ζ) (u:=u) hδ.le j m k r).clean q.val| ≤ _
    rw [completeGridWorld_on_grid hδ.le j hj]
    calc
      _ = |(w.clean q.val-pp q)+(pp q-gridClean δ u m.val q.val k (r q))| := by congr 1; ring
      _ ≤ |w.clean q.val-pp q|+|pp q-gridClean δ u m.val q.val k (r q)| := abs_add_le _ _
      _ ≤ _ := add_le_add (by rw [abs_sub_comm]; exact hdist q) (by rw [abs_sub_comm]; exact hr q)
  have hpos : 0 ≤ 1-2*ζ := by linarith
  change |w.observed q.val-w'.observed q.val| ≤ _
  unfold World.observed corrupt
  rw [show ζ+(1-2*ζ)*w.clean q.val-(ζ+(1-2*ζ)*w'.clean q.val) =
    (1-2*ζ)*(w.clean q.val-w'.clean q.val) by ring,abs_mul,abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left hclean hpos

#print axioms clean_project_legal
#print axioms gridClean_approx
#print axioms completeGridWorld_on_grid
#print axioms completeGridWorld_query_gap
#print axioms completeGridWorld_cover
end
end O35Formal
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- An actual finite bank of completed, persistent legal native worlds, with
two-sided additive finite-cap recovery comparison. Mesh radii may be made
arbitrarily small. Query meshes include only original rational interventions. -/
theorem native_finite_grid_sandwich (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (hu : utilityAdmissible lam u) (h η : ℝ) (hh : 0 < h) (hη : 0 < η)
    (k : ℕ) (hk : 0 < k) :
    ∃ S : Finset NativeLabel,∃ G : Finset (World lam δ ζ u K),
      ∀ ε : ℝ,∀ n : ℕ,
        (nativeFeasible lam δ ζ u K ε n → gridFeasible S G (ε+n*((1-2*ζ)*(h/δ))) n) ∧
        (gridFeasible S G ε n → nativeFeasible lam δ ζ u K
          (ε+η+n*((1-2*ζ)*(4*η/δ+1/(k:ℝ)))) n) := by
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
  · exact native_grid_upper hlam hz S G η _ hη.le (by positivity) hcover ε n

/-- Finite-grid exact-value brackets can have arbitrarily prescribed additive
accuracy at every deterministic native read cap. -/
theorem native_finite_grid_accuracy (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hz : 0 ≤ ζ ∧ ζ < 1/2)
    (hu : utilityAdmissible lam u) (n : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ S : Finset NativeLabel,∃ G : Finset (World lam δ ζ u K),
      ∀ ε : ℝ,
        (nativeFeasible lam δ ζ u K ε n → gridFeasible S G (ε+s) n) ∧
        (gridFeasible S G ε n → nativeFeasible lam δ ζ u K (ε+s) n) := by
  let h := s*δ/(4*((n:ℝ)+1))
  let η := min (s/4) (s*δ/(16*((n:ℝ)+1)))
  have hh : 0 < h := by dsimp [h]; positivity
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (4*((n:ℝ)+1)/s)
  have hk' : 0 < (k:ℝ) := (by positivity : 0 < 4*((n:ℝ)+1)/s).trans hk
  have hkNat : 0 < k := by exact_mod_cast hk'
  obtain ⟨S,G,hG⟩ := native_finite_grid_sandwich lam δ ζ u K hlam hδ hz hu h η hh hη k hkNat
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
  · intro hf
    obtain ⟨μ,hμ⟩ := (hG ε n).2 hf
    exact ⟨μ,fun w => by linarith [hμ w]⟩

#print axioms native_finite_grid_sandwich
#print axioms native_finite_grid_accuracy
end
end O35Formal
