import AdaptiveMoment
import O34Bridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def additiveGap (x y : Fin 2) : ℝ := (2*(x.val:ℝ)-1)/4+3*(2*(y.val:ℝ)-1)/4
def additiveUtility (d : Bool) (x y : Fin 2) : ℝ :=
  if d then (1+additiveGap x y)/2 else (1-additiveGap x y)/2

theorem additive_gap_eq : gap additiveUtility=additiveGap := by
  funext x y
  unfold gap additiveUtility
  simp; ring

theorem additive_utility_admissible : utilityAdmissible (1/10) additiveUtility := by
  unfold utilityAdmissible
  rw [additive_gap_eq]
  refine ⟨?_,?_,⟨1,1,by norm_num [additiveGap]⟩,⟨0,0,by norm_num [additiveGap]⟩,
    ⟨0,by norm_num [additiveGap]⟩,⟨0,by norm_num [additiveGap]⟩⟩
  · intro d x y
    cases d <;> fin_cases x <;> fin_cases y <;> norm_num [additiveUtility,additiveGap]
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [additiveGap]

theorem additive_pin_formulas (m : Model) :
    (score additiveGap m 2 0 = (if m.graph=.xy then (3/2)*m.theta 1 else (3/2)*m.theta 0)-1) ∧
    (score additiveGap m 3 0 = (if m.graph=.xy then (3/2)*m.theta 2 else (3/2)*m.theta 0)-1/2) ∧
    (score additiveGap m 0 2 = (if m.graph=.xy then (1/2)*m.theta 0 else (1/2)*m.theta 1)-1) ∧
    (score additiveGap m 0 3 = (if m.graph=.xy then (1/2)*m.theta 0 else (1/2)*m.theta 2)+1/2) := by
  rcases m with ⟨g,θ⟩
  cases g <;> simp [score,additiveGap,Op,bitMass,bitIndex,childParam,Fintype.sum_bool] <;> ring_nf <;> simp

theorem additive_score_inverse (m m' : Model)
    (hm : admissible (1/10) m) (hm' : admissible (1/10) m') (h : ℝ) (hh : 0≤h)
    (hp : ∀ i j,|score additiveGap m i j-score additiveGap m' i j|≤h) :
    nativeModelDistance m m'≤20*h := by
  obtain ⟨h20,h30,h02,h03⟩ := additive_pin_formulas m
  obtain ⟨h20',h30',h02',h03'⟩ := additive_pin_formulas m'
  have h1 := hp 2 0
  have h2 := hp 3 0
  have h3 := hp 0 2
  have h4 := hp 0 3
  rw [h20,h20',abs_le] at h1
  rw [h30,h30',abs_le] at h2
  rw [h02,h02',abs_le] at h3
  rw [h03,h03',abs_le] at h4
  have he := hm.2
  have he' := hm'.2
  cases hg : m.graph <;> cases hg' : m'.graph
  · simp [hg,hg'] at h1 h2 h3 h4
    unfold nativeModelDistance diam3
    rw [if_pos (hg.trans hg'.symm)]
    apply max_le
    · rw [abs_le]; constructor <;> linarith [h3.1,h3.2]
    · apply max_le <;> rw [abs_le] <;> constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  · simp [hg,hg'] at h1 h2 h3 h4
    have hx : |m.theta 1-m.theta 2|≤(4/3)*h := by
      rw [abs_le]; constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    unfold nativeModelDistance
    rw [if_neg (by rw [hg,hg']; decide)]
    linarith
  · simp [hg,hg'] at h1 h2 h3 h4
    have hx : |m'.theta 1-m'.theta 2|≤(4/3)*h := by
      rw [abs_le]; constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    unfold nativeModelDistance
    rw [if_neg (by rw [hg,hg']; decide)]
    linarith
  · simp [hg,hg'] at h1 h2 h3 h4
    unfold nativeModelDistance diam3
    rw [if_pos (hg.trans hg'.symm)]
    apply max_le
    · rw [abs_le]; constructor <;> linarith [h1.1,h1.2]
    · apply max_le <;> rw [abs_le] <;> constructor <;> linarith [h3.1,h3.2,h4.1,h4.2]

/-- A shared persistent legal table bounds the difference of any pure action
score. The witness is an actual rational anchor query. -/
theorem shared_table_score_forward {K : Set Model} {δ : ℝ} (hδ : 0≤δ)
    (p : Query→ℝ) (m m' : Model)
    (hm : m∈nativeFiber (1/10) δ additiveUtility K p)
    (hm' : m'∈nativeFiber (1/10) δ additiveUtility K p) (i j : Fin 4) :
    |score additiveGap m i j-score additiveGap m' i j|≤88*δ := by
  have hphys := nativeFiber_cube (by norm_num : (0:ℝ)≤1/10) p m hm
  have hphys' := nativeFiber_cube (by norm_num : (0:ℝ)≤1/10) p m' hm'
  let q := pureQuery i j
  let a := score additiveGap m i j
  let b := score additiveGap m' i j
  have hA : queryScore (gap additiveUtility) m q=a := by rw [additive_gap_eq,queryScore_pure]
  have hB : queryScore (gap additiveUtility) m' q=b := by rw [additive_gap_eq,queryScore_pure]
  have hab : -1≤a ∧ a≤1 := by
    have h := queryScore_bound (gap additiveUtility) m q hphys (utility_gap_bounds _ _ additive_utility_admissible)
    rw [hA] at h; exact abs_le.mp h
  have hb : -1≤b ∧ b≤1 := by
    have h := queryScore_bound (gap additiveUtility) m' q hphys' (utility_gap_bounds _ _ additive_utility_admissible)
    rw [hB] at h; exact abs_le.mp h
  change |a-b|≤88*δ
  by_cases hzero : a=b
  · simp [hzero,hδ]
  have hpos : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hzero)
  obtain ⟨q',c,hc,hcut⟩ := native_anchor_cut (1/10) additiveUtility additive_utility_admissible
    (by norm_num) q ((a+b)/2) (|a-b|/44)
    ⟨by linarith [hab.1,hb.1],by linarith [hab.2,hb.2]⟩ (by positivity)
  norm_num at hc
  have hcut0 := hcut m hphys
  have hcut1 := hcut m' hphys'
  rw [hA,abs_le] at hcut0
  rw [hB,abs_le] at hcut1
  have hleg0 := (hm.2.2 q').2.2
  have hleg1 := (hm'.2.2 q').2.2
  have hp := hm.2.2 q'
  rcases lt_or_gt_of_ne hzero with hl|hl
  · rw [abs_of_neg (sub_neg.mpr hl)] at hcut0 hcut1 ⊢
    have hs0 : queryScore (gap additiveUtility) m q'≤-(b-a)/44 := by nlinarith [hcut0.2,mul_nonneg (show 0≤b-a by linarith) (show 0≤c-1/11 by linarith)]
    have hs1 : (b-a)/44≤queryScore (gap additiveUtility) m' q' := by nlinarith [hcut1.1,mul_nonneg (show 0≤b-a by linarith) (show 0≤c-1/11 by linarith)]
    unfold regret at hleg0 hleg1
    rw [max_eq_right (by linarith : queryScore (gap additiveUtility) m q'≤0),
      max_eq_left (by linarith : 0≤-queryScore (gap additiveUtility) m q'),zero_mul,zero_add] at hleg0
    rw [max_eq_left (by linarith : 0≤queryScore (gap additiveUtility) m' q'),
      max_eq_right (by linarith : -queryScore (gap additiveUtility) m' q'≤0),zero_mul,add_zero] at hleg1
    have hn0 := mul_le_mul_of_nonneg_right (show (b-a)/44≤-queryScore (gap additiveUtility) m q' by linarith) hp.1
    have hn1 := mul_le_mul_of_nonneg_right hs1 (sub_nonneg.mpr hp.2.1)
    nlinarith
  · rw [abs_of_pos (sub_pos.mpr hl)] at hcut0 hcut1 ⊢
    have hs0 : (a-b)/44≤queryScore (gap additiveUtility) m q' := by nlinarith [hcut0.1,mul_nonneg (show 0≤a-b by linarith) (show 0≤c-1/11 by linarith)]
    have hs1 : queryScore (gap additiveUtility) m' q'≤-(a-b)/44 := by nlinarith [hcut1.2,mul_nonneg (show 0≤a-b by linarith) (show 0≤c-1/11 by linarith)]
    unfold regret at hleg0 hleg1
    rw [max_eq_left (by linarith : 0≤queryScore (gap additiveUtility) m q'),
      max_eq_right (by linarith : -queryScore (gap additiveUtility) m q'≤0),zero_mul,add_zero] at hleg0
    rw [max_eq_right (by linarith : queryScore (gap additiveUtility) m' q'≤0),
      max_eq_left (by linarith : 0≤-queryScore (gap additiveUtility) m' q'),zero_mul,zero_add] at hleg1
    have hn0 := mul_le_mul_of_nonneg_right hs0 (sub_nonneg.mpr hp.2.1)
    have hn1 := mul_le_mul_of_nonneg_right (show (a-b)/44≤-queryScore (gap additiveUtility) m' q' by linarith) hp.1
    nlinarith

theorem additive_O34_ambient : O34Local (1/10) additiveUtility Set.univ 1760 1 := by
  intro δ hd hd' p m hm m' hm'
  have h := additive_score_inverse m m' hm.2.1 hm'.2.1 (88*δ) (by positivity)
    (fun i j => shared_table_score_forward hd.le p m m' hm hm' i j)
  linarith

def scalarModel (x : ℝ) : Model :=
  ⟨.xy,fun i => if i=0 then 7/20+3/10*x else if i=1 then 1/4 else 3/4⟩

theorem scalar_admissible (x : ℝ) (hx : 0≤x ∧ x≤1) : admissible (1/10) (scalarModel x) := by
  unfold admissible scalarModel
  constructor
  · intro i
    fin_cases i <;> simp <;> norm_num <;> constructor <;> linarith [hx.1,hx.2]
  · change (1/10:ℝ) ≤ |(if (1:Fin 3)=0 then 7/20+3/10*x else if (1:Fin 3)=1 then 1/4 else 3/4) - (if (2:Fin 3)=0 then 7/20+3/10*x else if (2:Fin 3)=1 then 1/4 else 3/4)|
    rw [if_neg (by decide : (1:Fin 3)≠0),if_pos rfl,if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1)]
    norm_num

def scalarLocus : Set Model := (scalarModel '' Icc (0:ℝ) 1)

theorem scalarLocus_compact :
    IsCompact {x : NativeReportSpace | coordModel x∈scalarLocus ∧ admissible (1/10) (coordModel x)} := by
  let f : Icc (0:ℝ) 1 → NativeReportSpace := fun x => modelCoord (scalarModel x)
    (admissible_truth _ _ (by norm_num) (scalar_admissible x x.property))
  have hf : Continuous f := by
    unfold f modelCoord scalarModel
    apply continuous_const.prodMk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    fin_cases i <;> simp only [Fin.isValue,Fin.reduceEq,if_true,if_false]
    · exact continuous_const.add (continuous_const.mul continuous_subtype_val)
    · exact continuous_const
    · exact continuous_const
  have heq : {x : NativeReportSpace | coordModel x∈scalarLocus ∧ admissible (1/10) (coordModel x)} = range f := by
    ext x
    constructor
    · rintro ⟨⟨a,ha,he⟩,hx⟩
      refine ⟨⟨a,ha⟩,?_⟩
      have hmodel : coordModel (f ⟨a,ha⟩)=coordModel x := by rw [show f ⟨a,ha⟩=modelCoord (scalarModel a) _ from rfl,coordModel_modelCoord,he]
      cases x with
      | mk b θ =>
        cases b <;> simp [f,modelCoord,scalarModel,coordModel,graphOfBit] at hmodel ⊢
        funext i
        exact Subtype.ext (congrFun hmodel i)
    · rintro ⟨a,rfl⟩
      change coordModel (modelCoord (scalarModel a) _)∈scalarLocus ∧ admissible (1/10) (coordModel (modelCoord (scalarModel a) _))
      rw [coordModel_modelCoord]
      exact ⟨⟨a,a.property,rfl⟩,scalar_admissible a a.property⟩
  rw [heq]
  exact isCompact_range hf

theorem scalarLocus_O34 : O34Local (1/10) additiveUtility scalarLocus 1760 1 := by
  intro δ hd hd' p m hm m' hm'
  exact additive_O34_ambient δ hd hd' p m ⟨mem_univ _,hm.2⟩ m' ⟨mem_univ _,hm'.2⟩

#print axioms additive_utility_admissible
#print axioms additive_pin_formulas
#print axioms additive_score_inverse
#print axioms shared_table_score_forward
#print axioms additive_O34_ambient
#print axioms scalar_admissible
#print axioms scalarLocus_compact
#print axioms scalarLocus_O34
end
end O35Formal
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def scalarOptimalWorld (ζ x : ℝ) (hx : 0≤x ∧ x≤1) :
    World (1/10) 0 ζ additiveUtility scalarLocus where
  truth := scalarModel x
  in_locus := ⟨x,hx,rfl⟩
  margin := scalar_admissible x hx
  clean := fun q => if 0≤queryScore (gap additiveUtility) (scalarModel x) q then 1 else 0
  probability := fun q => by split <;> norm_num
  legal := by
    intro q
    split
    · rename_i h
      simp [regret,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · rename_i h
      have h' := le_of_not_ge h
      simp [regret,max_eq_right h',max_eq_left (neg_nonneg.mpr h')]

def clipCoordinate (v : NativeReportSpace) : ℝ :=
  project 0 1 (((v.2 0:ℝ)-7/20)/(3/10))

theorem clipCoordinate_bounds (v : NativeReportSpace) : 0≤clipCoordinate v ∧ clipCoordinate v≤1 :=
  project_in_interval 0 1 _ (by norm_num)

theorem scalar_physical_lower (x : ℝ) (hx : 0≤x ∧ x≤1) (v : NativeReportSpace) :
    (3/10:ℝ)*|x-clipCoordinate v|≤nativeReportLoss (scalarModel x) v := by
  have hc := clipCoordinate_bounds v
  have hdist : |x-clipCoordinate v|≤|x-(((v.2 0:ℝ)-7/20)/(3/10))| := by
    rw [abs_sub_comm x,abs_sub_comm x]
    exact project_lipschitz_to_legal 0 1 _ _ hx
  unfold nativeReportLoss physicalLoss scalarModel reportOf
  simp only [Fin.isValue,if_true]
  split
  · have he : (3/10:ℝ)*|x-(((v.2 0:ℝ)-7/20)/(3/10))|=|7/20+3/10*x-(v.2 0:ℝ)| := by
      have he' : (3/10:ℝ)*(x-(((v.2 0:ℝ)-7/20)/(3/10)))=7/20+3/10*x-(v.2 0:ℝ) := by ring
      rw [← he',abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3/10)]
    rw [← he] at *
    exact (mul_le_mul_of_nonneg_left hdist (by norm_num)).trans (le_max_left _ _)
  · have hh : |x-clipCoordinate v|≤1 := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hc.1,hc.2]
    linarith

def momentSum : ℝ := fourthRoot (1/5)+fourthRoot (4/5)
def momentBase : ℝ := momentSum^4/8

theorem momentSum_nonneg : 0≤momentSum := add_nonneg (fourthRoot_nonneg _) (fourthRoot_nonneg _)
theorem momentSum_pos : 0<momentSum := add_pos_of_pos_of_nonneg
  (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) (fourthRoot_nonneg _)

theorem momentBase_exact : momentBase=(17+12*Real.sqrt 2)/40 := by
  have hm : fourthRoot (4/5)=Real.sqrt 2*fourthRoot (1/5) := by
    have h4 : Real.sqrt 4=2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    have hr : fourthRoot 4=Real.sqrt 2 := by unfold fourthRoot; rw [h4]
    have h := fourthRoot_mul 4 (1/5) (by norm_num)
    rw [show (4:ℝ)*(1/5)=4/5 by norm_num,hr] at h
    exact h
  have h0 : fourthRoot (1/5)^4=(1/5:ℝ) := fourthRoot_pow4 _ (by norm_num)
  have hsq : Real.sqrt 2 ^ 2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  unfold momentBase momentSum
  rw [hm]
  have h : (fourthRoot (1/5)+Real.sqrt 2*fourthRoot (1/5))^4 =
      (1+Real.sqrt 2)^4*fourthRoot (1/5)^4 := by ring
  rw [h,h0]
  have h' : (1+Real.sqrt 2)^4=17+12*Real.sqrt 2 := by
    nlinarith [congrArg (fun x : ℝ => x*Real.sqrt 2) hsq,congrArg (fun x : ℝ => x*x) hsq]
  rw [h']; ring

theorem momentBase_bounds : 0<momentBase ∧ momentBase<1 := by
  rw [momentBase_exact]
  have hs := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 ^ 2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 3/2 := by
    by_contra! hn
    nlinarith
  constructor <;> linarith

theorem scalarOptimalWorld_moment (x : ℝ) (hx : 0≤x ∧ x≤1) (q : NativeLabel) :
    momentSum≤fourthRoot (nativeLabelMean (scalarOptimalWorld (1/5) x hx) q)+
      fourthRoot (1-nativeLabelMean (scalarOptimalWorld (1/5) x hx) q) := by
  cases q with
  | none =>
    change momentSum≤fourthRoot (1/2)+fourthRoot (1-1/2)
    norm_num
    have h := momentBase_bounds.2
    have h8 : momentSum^4<8 := by unfold momentBase at h; linarith
    have heq : (fourthRoot (1/2)+fourthRoot (1/2))^4=(8:ℝ) := by
      have hs := fourthRoot_pow4 (1/2) (by norm_num)
      nlinarith
    by_contra! hneg
    have hh := pow_le_pow_left₀ (add_nonneg (fourthRoot_nonneg _) (fourthRoot_nonneg _)) hneg.le 4
    rw [heq] at hh
    linarith
  | some q =>
    let p : ℝ := if 0≤queryScore (gap additiveUtility) (scalarModel x) q then 1 else 0
    change momentSum≤fourthRoot (corrupt (1/5) p)+fourthRoot (1-corrupt (1/5) p)
    unfold p
    split <;> norm_num [corrupt,momentSum] <;> linarith

theorem rootGrid_bounds {M : ℕ} (hM : 0<M) (i : Fin M) : 0≤rootGrid i ∧ rootGrid i≤1 := by
  unfold rootGrid
  have hMp : 0<(M:ℝ) := by exact_mod_cast hM
  constructor
  · positivity
  · apply (div_le_iff₀ hMp).2
    rw [one_mul]
    exact_mod_cast i.isLt.le

theorem scalarGrid_native_lower (M : ℕ) (hM : 0<M) (n : ℕ) (t : NativePurePolicy n) :
    (3/10:ℝ)*((M:ℝ)*momentBase^n/36-1)≤
      ∑ i : Fin M,nativeFullRisk (scalarOptimalWorld (1/5) (rootGrid i) (rootGrid_bounds hM i)) n t := by
  let w : Fin M→World (1/10) 0 (1/5) additiveUtility scalarLocus :=
    fun i => scalarOptimalWorld (1/5) (rootGrid i) (rootGrid_bounds hM i)
  exact adaptive_scalar_grid_lower n M hM w momentSum (3/10) momentSum_nonneg (by norm_num)
    (by norm_num) (fun i q => scalarOptimalWorld_moment _ _ q) clipCoordinate clipCoordinate_bounds
    (fun i v => scalar_physical_lower (rootGrid i) (rootGrid_bounds hM i) v) t

/-- Uniform expected-loss obstruction for every cap and every privately
randomized unrestricted adaptive policy on the admissible scalar locus.
The finite grid may be taken arbitrarily fine after the policy is fixed. -/
theorem scalar_noise_lower (n : ℕ) (ε : ℝ)
    (hf : nativeFeasible (1/10) 0 (1/5) additiveUtility scalarLocus ε n) :
    (3/10:ℝ)*momentBase^n/36≤ε := by
  obtain ⟨μ,hμ⟩ := hf
  by_contra! h
  let gap := (3/10:ℝ)*momentBase^n/36-ε
  have hg : 0<gap := by dsimp [gap]; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt ((3/10:ℝ)/gap)
  have hMpos : 0<(M:ℝ) := (by positivity : 0<(3/10:ℝ)/gap).trans hM
  have hMnat : 0<M := by exact_mod_cast hMpos
  let w : Fin M→World (1/10) 0 (1/5) additiveUtility scalarLocus :=
    fun i => scalarOptimalWorld (1/5) (rootGrid i) (rootGrid_bounds hMnat i)
  let P : Measure (NativePurePolicy n) := μ
  have hI : ∀ i, Integrable (nativeFullRisk (w i) n) P := by
    intro i
    apply Integrable.of_bound (nativeFullRisk_continuous (w i) n).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeFullRisk_bounds (w i) (by norm_num) (by norm_num) n t).1]
    exact (nativeFullRisk_bounds (w i) (by norm_num) (by norm_num) n t).2
  have hpt : ∀ t : NativePurePolicy n,(3/10:ℝ)*((M:ℝ)*momentBase^n/36-1)≤∑ i,nativeFullRisk (w i) n t :=
    scalarGrid_native_lower M hMnat n
  have h := integral_mono (integrable_const ((3/10:ℝ)*((M:ℝ)*momentBase^n/36-1)))
    (integrable_finsetSum _ (fun i _ => hI i)) hpt
  rw [integral_finsetSum _ (fun i _ => hI i)] at h
  have hh : (3/10:ℝ)*((M:ℝ)*momentBase^n/36-1)≤∑ i,nativeExpectedRisk (w i) n μ := by simpa [P,nativeExpectedRisk] using h
  have hsum : (∑ i,nativeExpectedRisk (w i) n μ)≤(M:ℝ)*ε := by
    calc
      _ ≤ ∑ _ : Fin M,ε := Finset.sum_le_sum (fun i _ => hμ (w i))
      _ = _ := by simp
  have hg' := (div_lt_iff₀ hg).1 hM
  dsimp [gap] at hg'
  linarith

def capNats (ζ : ℝ) : ℝ := Real.log 2 + ζ*Real.log ζ + (1-ζ)*Real.log (1-ζ)

/-- At the original 20% noise level the checked lower exponential factor
is strictly slower than the proposed Shannon expected-loss multiplier. -/
theorem momentBase_shannon_gap : -Real.log momentBase<capNats (1/5) := by
  have hB := momentBase_bounds
  have hb : (21/25:ℝ)<momentBase := by
    rw [momentBase_exact]
    have hsq : Real.sqrt 2 ^ 2=(2:ℝ) := Real.sq_sqrt (by norm_num)
    have ht : (7/5:ℝ)<Real.sqrt 2 := by
      by_contra! hn
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hpow : (3125/8192:ℝ)<momentBase^5 := by
    calc
      _ < (21/25:ℝ)^5 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hb.le 5
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<3125/8192) hpow
  have he : (3125/8192:ℝ)=(5:ℝ)^5/((2:ℝ)^5*(4:ℝ)^4) := by norm_num
  rw [he,Real.log_div (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at h
  unfold capNats
  have ha : Real.log (1/5:ℝ)= - Real.log 5 := by rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
  have hb' : Real.log (1-(1/5:ℝ))=Real.log 4-Real.log 5 := by
    rw [show 1-(1/5:ℝ)=4/5 by norm_num,Real.log_div (by norm_num) (by norm_num)]
  rw [ha,hb']
  push_cast at h
  linarith

#print axioms scalarOptimalWorld_moment
#print axioms scalarGrid_native_lower
#print axioms scalar_noise_lower
#print axioms momentBase_exact
#print axioms momentBase_bounds
#print axioms momentBase_shannon_gap
end
end O35Formal
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def scalarCutWeight (c : ℚ) : ℚ := 1/(73/40-3/20*c)

theorem scalarCutWeight_bounds (c : ℚ) (hc : 0≤c ∧ c≤1) :
    0<scalarCutWeight c ∧ scalarCutWeight c≤1 := by
  unfold scalarCutWeight
  have hden : 0 < (73/40:ℚ)-3/20*c := by linarith [hc.2]
  exact ⟨one_div_pos.mpr hden,(div_le_iff₀ hden).2 (by linarith [hc.2])⟩

def scalarCut (c : ℚ) : Query :=
  if h : 0≤c ∧ c≤1 then
    mixQuery (pureQuery 0 2) (pureQuery 3 3) (scalarCutWeight c)
      ⟨(scalarCutWeight_bounds c h).1.le,(scalarCutWeight_bounds c h).2⟩
  else pureQuery 0 2

theorem scalarCut_queryScore (c : ℚ) (hc : 0≤c ∧ c≤1) (x : ℝ) :
    queryScore (gap additiveUtility) (scalarModel x) (scalarCut c) =
      ((scalarCutWeight c):ℝ)*(3/20)*(x-(c:ℝ)) := by
  unfold scalarCut
  rw [dif_pos hc,queryScore_mix,additive_gap_eq,queryScore_pure,queryScore_pure]
  have ha : score additiveGap (scalarModel x) 0 2 = -33/40+3/20*x := by
    have h := (additive_pin_formulas (scalarModel x)).2.2.1
    change score additiveGap (scalarModel x) 0 2=(1/2:ℝ)*(7/20+3/10*x)-1 at h
    linarith
  have hb : score additiveGap (scalarModel x) 3 3=1 := by
    have h := score_set_set additiveGap (scalarModel x) (1:Fin 2) (1:Fin 2)
    norm_num [setProfile,additiveGap] at h
    exact h
  rw [ha,hb]
  have hden : 0 < (73/40:ℝ)-3/20*(c:ℝ) := by
    have h : (c:ℝ)≤1 := by exact_mod_cast hc.2
    linarith
  have hweight : ((scalarCutWeight c):ℝ)*(73/40-3/20*(c:ℝ))=1 := by
    unfold scalarCutWeight
    push_cast
    rw [one_div,mul_comm,mul_inv_cancel₀ (ne_of_gt hden)]
  nlinarith [hweight]

def scalarReport (c : ℚ) : NativeReportSpace :=
  if h : 0≤c ∧ c≤1 then modelCoord (scalarModel c)
    (admissible_truth _ _ (by norm_num) (scalar_admissible c ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩))
  else bareReport

theorem scalarReport_loss (c : ℚ) (hc : 0≤c ∧ c≤1) (x : ℝ) :
    nativeReportLoss (scalarModel x) (scalarReport c)=(3/10:ℝ)*|x-(c:ℝ)| := by
  unfold scalarReport
  rw [dif_pos hc]
  let m := scalarModel (c:ℝ)
  let y := modelCoord m (admissible_truth _ _ (by norm_num : (0:ℝ)≤1/10)
    (scalar_admissible c ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩))
  change nativeReportLoss (scalarModel x) y = _
  have he := coordModel_modelCoord m (admissible_truth _ _ (by norm_num : (0:ℝ)≤1/10)
    (scalar_admissible c ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩))
  have hg : (reportOf y).graph = m.graph := congrArg Model.graph he
  have ht : (reportOf y).theta = m.theta := congrArg Model.theta he
  unfold nativeReportLoss physicalLoss
  rw [hg,ht]
  have hgraph : (scalarModel x).graph=m.graph := rfl
  rw [if_pos hgraph]
  simp [m,scalarModel]
  rw [show (3/10:ℝ)*x-3/10*(c:ℝ)=(3/10:ℝ)*(x-(c:ℝ)) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3/10)]

theorem zero_regret_positive {lam ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam 0 ζ u K) (q : Query) (h : 0<queryScore (gap u) w.truth q) : w.clean q=1 := by
  have hl := w.legal q
  unfold regret at hl
  rw [max_eq_left h.le,max_eq_right (neg_nonpos.mpr h.le),zero_mul,add_zero] at hl
  have hp := w.probability q
  nlinarith [mul_nonneg h.le (sub_nonneg.mpr hp.2)]
theorem zero_regret_negative {lam ζ : ℝ} {u : Utility} {K : Set Model}
    (w : World lam 0 ζ u K) (q : Query) (h : queryScore (gap u) w.truth q<0) : w.clean q=0 := by
  have hl := w.legal q
  unfold regret at hl
  rw [max_eq_right h.le,max_eq_left (neg_nonneg.mpr h.le),zero_mul,zero_add] at hl
  have hp := w.probability q
  nlinarith [mul_nonneg (neg_nonneg.mpr h.le) hp.1]

def scalarBisect : (n : ℕ) → ℚ → ℚ → NativePurePolicy n
  | 0,l,r => scalarReport ((l+r)/2)
  | n+1,l,r => (some (scalarCut ((l+r)/2)),scalarBisect n l ((l+r)/2),scalarBisect n ((l+r)/2) r)

theorem scalarBisect_bound (w : World (1/10) 0 0 additiveUtility scalarLocus)
    (x : ℝ) (hw : w.truth=scalarModel x) :
    ∀ (n : ℕ) (l r : ℚ),0≤l → l≤r → r≤1 → (l:ℝ)≤x → x≤(r:ℝ) →
      nativeFullRisk w n (scalarBisect n l r)≤(3/10:ℝ)*((r:ℝ)-(l:ℝ))/2^(n+1) := by
  intro n
  induction n with
  | zero =>
    intro l r hl hlr hr hxl hxr
    let c := (l+r)/2
    have hc : 0≤c ∧ c≤1 := by dsimp [c]; constructor <;> linarith
    change nativeReportLoss w.truth (scalarReport c)≤_
    rw [hw,scalarReport_loss c hc x]
    have h : |x-(c:ℝ)|≤((r:ℝ)-(l:ℝ))/2 := by
      have he : (c:ℝ)=((l:ℝ)+(r:ℝ))/2 := by dsimp [c]; push_cast; norm_num
      rw [he,abs_le]
      constructor <;> linarith
    norm_num
    linarith
  | succ n ih =>
    intro l r hl hlr hr hxl hxr
    let c := (l+r)/2
    have hc : 0≤c ∧ c≤1 := by dsimp [c]; constructor <;> linarith
    have hlc : l≤c := by dsimp [c]; linarith
    have hcr : c≤r := by dsimp [c]; linarith
    have he : (c:ℝ)=((l:ℝ)+(r:ℝ))/2 := by dsimp [c]; push_cast; norm_num
    have hleft (hx : x≤(c:ℝ)) := ih l c hl hlc hc.2 hxl hx
    have hright (hx : (c:ℝ)≤x) := ih c r hc.1 hcr hr hx hxr
    have hlwidth : (3/10:ℝ)*((c:ℝ)-(l:ℝ))/2^(n+1)=(3/10:ℝ)*((r:ℝ)-(l:ℝ))/2^(n+1+1) := by
      rw [he,pow_succ]; ring
    have hrwidth : (3/10:ℝ)*((r:ℝ)-(c:ℝ))/2^(n+1)=(3/10:ℝ)*((r:ℝ)-(l:ℝ))/2^(n+1+1) := by
      rw [he,pow_succ]; ring
    have hscore := scalarCut_queryScore c hc x
    rw [← hw] at hscore
    have hrpos : 0<(scalarCutWeight c:ℝ) := by exact_mod_cast (scalarCutWeight_bounds c hc).1
    change (1-w.observed (scalarCut c))*nativeFullRisk w n (scalarBisect n l c)+
      w.observed (scalarCut c)*nativeFullRisk w n (scalarBisect n c r)≤_
    norm_num only [World.observed,corrupt,mul_zero,sub_zero,one_mul,zero_add]
    rcases lt_trichotomy x (c:ℝ) with h|h|h
    · have hneg : queryScore (gap additiveUtility) w.truth (scalarCut c)<0 := by
        rw [hscore]; exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h)
      have hp := zero_regret_negative w (scalarCut c) hneg
      rw [hp,sub_zero,one_mul,zero_mul,add_zero]
      exact (hleft h.le).trans_eq hlwidth
    · have h0 := hleft h.le
      have h1 := hright h.ge
      rw [hlwidth] at h0
      rw [hrwidth] at h1
      have hp := w.probability (scalarCut c)
      have h2 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp.2)
      have h3 := mul_le_mul_of_nonneg_left h1 hp.1
      nlinarith
    · have hpositive : 0<queryScore (gap additiveUtility) w.truth (scalarCut c) := by
        rw [hscore]; exact mul_pos (by positivity) (sub_pos.mpr h)
      have hp := zero_regret_positive w (scalarCut c) hpositive
      rw [hp,sub_self,zero_mul,one_mul,zero_add]
      exact (hright h.le).trans_eq hrwidth

theorem scalar_noiseless_upper (n : ℕ) :
    nativeFeasible (1/10) 0 0 additiveUtility scalarLocus ((3/10:ℝ)/2^(n+1)) n := by
  classical
  let t := scalarBisect n 0 1
  let S : Finset (NativePurePolicy n) := {t}
  have ha : ∀ y ∈ S,0≤(1:ℝ) := by intros; norm_num
  have hs : ∑ _ ∈ S,(1:ℝ)=1 := by simp [S]
  refine ⟨finiteLaw S (fun _ => 1) ha hs,?_⟩
  intro w
  unfold nativeExpectedRisk
  rw [finiteLaw_integral]
  simp only [S,Finset.sum_singleton,one_mul]
  obtain ⟨x,hx,hw⟩ := w.in_locus
  simpa [t] using scalarBisect_bound w x hw.symm n 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by simpa using hx.1) (by simpa using hx.2)

#print axioms scalarCut_queryScore
#print axioms scalarReport_loss
#print axioms scalarBisect_bound
#print axioms scalar_noiseless_upper
end
end O35Formal
open Set MeasureTheory
namespace O35Formal
noncomputable section

def scalarTolerance (k : ℕ) : ℝ := (3/10:ℝ)/(2:ℝ)^(k+1)
def scalarShannonFactor : ℝ := Real.log 2/capNats (1/5)
def scalarLowerFactor : ℝ := Real.log 2/(-Real.log momentBase)

theorem scalar_factor_gap : scalarShannonFactor<scalarLowerFactor := by
  have hB := momentBase_bounds
  have hpos : 0 < -Real.log momentBase := neg_pos.mpr ((Real.log_neg_iff hB.1).2 hB.2)
  have hc : 0<capNats (1/5) := hpos.trans momentBase_shannon_gap
  unfold scalarShannonFactor scalarLowerFactor
  apply (div_lt_div_iff₀ hc hpos).2
  exact mul_lt_mul_of_pos_left momentBase_shannon_gap (Real.log_pos (by norm_num))

theorem scalar_noisy_log_bound (k n : ℕ)
    (hf : nativeFeasible (1/10) 0 (1/5) additiveUtility scalarLocus (scalarTolerance k) n) :
    ((k:ℝ)+1)*Real.log 2-Real.log 36 ≤ (n:ℝ)*(-Real.log momentBase) := by
  have h := scalar_noise_lower n _ hf
  have hB := momentBase_bounds
  have hL : 0<(3/10:ℝ)*momentBase^n/36 := div_pos (mul_pos (by norm_num) (pow_pos hB.1 _)) (by norm_num)
  have hl := Real.log_le_log hL h
  unfold scalarTolerance at hl
  rw [Real.log_div (x:=(3/10:ℝ)*momentBase^n) (y:=36) (ne_of_gt (mul_pos (by norm_num) (pow_pos hB.1 _))) (by norm_num),
    Real.log_mul (x:=(3/10:ℝ)) (y:=momentBase^n) (by norm_num) (pow_ne_zero _ (ne_of_gt hB.1)),
    Real.log_pow momentBase n,
    Real.log_div (x:=(3/10:ℝ)) (y:=(2:ℝ)^(k+1)) (by norm_num) (by positivity),
    Real.log_pow (2:ℝ) (k+1)] at hl
  push_cast at hl
  linarith

/-- The proposed sharp reciprocal-Shannon multiplier is impossible on an
admissible compact native scalar locus, at the original 20% response noise.
Every sufficiently fine dyadic target can be reached noiselessly within k
reads but requires strictly more than the proposed coefficient times k. -/
theorem native_shannon_multiplier_counterexample :
    IsCompact {x : NativeReportSpace | coordModel x∈scalarLocus ∧ admissible (1/10) (coordModel x)} ∧
    O34Local (1/10) additiveUtility Set.univ 1760 1 ∧
    utilityAdmissible (1/10) additiveUtility ∧
    ∃ C : ℝ, scalarShannonFactor<C ∧ ∃ k0 : ℕ,∀ k≥k0,
      nativeFeasible (1/10) 0 0 additiveUtility scalarLocus (scalarTolerance k) k ∧
      ∀ n : ℕ,nativeFeasible (1/10) 0 (1/5) additiveUtility scalarLocus (scalarTolerance k) n →
        C*k≤n := by
  let A := -Real.log momentBase
  have hA : 0<A := neg_pos.mpr ((Real.log_neg_iff momentBase_bounds.1).2 momentBase_bounds.2)
  let C := (scalarShannonFactor+scalarLowerFactor)/2
  have hC : scalarShannonFactor<C ∧ C<scalarLowerFactor := by dsimp [C]; constructor <;> linarith [scalar_factor_gap]
  have hD : 0<Real.log 2-C*A := by
    have hh : C<Real.log 2/A := hC.2
    exact sub_pos.mpr ((lt_div_iff₀ hA).1 hh)
  obtain ⟨k0,hk0⟩ := exists_nat_gt (Real.log 36/(Real.log 2-C*A))
  refine ⟨scalarLocus_compact,additive_O34_ambient,additive_utility_admissible,C,hC.1,k0,?_⟩
  intro k hk
  constructor
  · exact scalar_noiseless_upper k
  · intro n hf
    have hLog := scalar_noisy_log_bound k n hf
    have hcast : (k0:ℝ)≤k := by exact_mod_cast hk
    have hh := (div_lt_iff₀ hD).1 (hk0.trans_le hcast)
    have hLn : 0<Real.log 2 := Real.log_pos (by norm_num)
    change C*(k:ℝ)≤(n:ℝ)
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad hA
    dsimp [A] at hh hbad'
    nlinarith

#print axioms scalar_factor_gap
#print axioms scalar_noisy_log_bound
#print axioms native_shannon_multiplier_counterexample
end
end O35Formal
