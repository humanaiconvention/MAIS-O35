import SequenceLeaf
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Recursive sequence-form LP. The variable r is an upper bound on
unnormalized physical risk for every row. Expanding recursion gives the
history realization weights and leaf cone of the sequence form. -/
def nativeSequenceFeas {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) :
    ℕ → ℝ → (↥G → ℝ) → Prop
  | 0,a,r => 0≤a ∧ a≤1 ∧ (∀ i,0≤r i ∧ r i≤a) ∧
      ∃ w : Bool → ℝ,sequenceLeafCone (fun i : ↥G => i.val.truth) a w r
  | n+1,a,r => 0≤a ∧ a≤1 ∧ (∀ i,0≤r i ∧ r i≤a) ∧
      ∃ b : ↥S → ℝ, ∃ v : ↥S → Bool → ↥G → ℝ,
        (∑ q,b q)=a ∧
        (∀ q c,nativeSequenceFeas S G n (b q) (v q c)) ∧
        ∀ i, (∑ q,((1-nativeLabelMean i.val q.val)*v q false i+
          nativeLabelMean i.val q.val*v q true i))≤r i

theorem nativeSequenceFeas_mass {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K))
    (n : ℕ) (a : ℝ) (r : ↥G → ℝ) (h : nativeSequenceFeas S G n a r) :
    0≤a ∧ a≤1 ∧ ∀ i,0≤r i ∧ r i≤a := by
  cases n <;> exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem weighted_choice {I : Type} [Fintype I] [Nonempty I] (b c : I → ℝ)
    (hb : ∀ i,0≤b i) (a t : ℝ) (ha : 0<a) (hs : ∑ i,b i=a)
    (h : (∑ i,b i*c i)≤t) : ∃ i,a*c i≤t := by
  by_contra! hn
  have hpos : ∃ i,0<b i := by
    by_contra! hnone
    have hz : ∑ i,b i≤0 := by exact Finset.sum_nonpos (fun i _ => hnone i)
    linarith
  obtain ⟨i,hi⟩ := hpos
  have hsum : (∑ j,b j*t)<∑ j,b j*(a*c j) :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hn j).le (hb j))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (hn i) hi⟩
  rw [←Finset.sum_mul,hs] at hsum
  have heq : (∑ j,b j*(a*c j))=a*(∑ j,b j*c j) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
  rw [heq] at hsum
  nlinarith [mul_le_mul_of_nonneg_left h ha.le]

theorem native_sequence_Bayes {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) (hS : S.Nonempty)
    (hlam : 0≤lam) (hz : 0≤ζ ∧ ζ<1/2) :
    ∀ n (a : ℝ) (r z : ↥G → ℝ), (∀ i,0≤z i) → nativeSequenceFeas S G n a r →
    ∃ t : NativePurePolicy n,t∈treesWithin (↑S : Set NativeLabel) n ∧
      a*(∑ i,z i*nativeFullRisk i.val n t)≤∑ i,z i*r i := by
  classical
  letI : Nonempty ↥S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  intro n
  induction n with
  | zero =>
    intro a r z hz0 h
    obtain ⟨ha,ha1,hr,w,hw⟩ := h
    obtain ⟨y,hy,hyR⟩ := sequenceLeafCone_realize (fun i : ↥G => i.val.truth)
      (fun i => admissible_truth lam _ hlam i.val.margin) a w r hw
    have hsum : ∑ b : Bool,w b=a := by rw [Fintype.sum_bool,add_comm,hw.2.1]
    have hcomb : (∑ b : Bool,w b*(∑ i,z i*nativeFullRisk i.val 0 (y b)))≤∑ i,z i*r i := by
      rw [Fintype.sum_bool]
      simp_rw [Finset.mul_sum]
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      change w true*(z i*nativeReportLoss i.val.truth (y true))+
        w false*(z i*nativeReportLoss i.val.truth (y false))≤z i*r i
      nlinarith [mul_le_mul_of_nonneg_left (hyR i) (hz0 i)]
    by_cases hza : a=0
    · refine ⟨y false,Set.mem_univ _,?_⟩
      rw [hza,zero_mul]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hz0 i) (hr i).1)
    · obtain ⟨b,hb⟩ := weighted_choice w (fun b => ∑ i,z i*nativeFullRisk i.val 0 (y b))
        hw.1 a _ (lt_of_le_of_ne ha (Ne.symm hza)) hsum hcomb
      exact ⟨y b,Set.mem_univ _,hb⟩
  | succ n ih =>
    intro a r z hz0 h
    obtain ⟨ha,ha1,hr,b,v,hs,hv,hR⟩ := h
    let π : ↥G → ↥S → Bool → ℝ := fun i q c =>
      if c then nativeLabelMean i.val q.val else 1-nativeLabelMean i.val q.val
    have hp (i : ↥G) (q : ↥S) (c : Bool) : 0≤π i q c := by
      cases c
      · exact sub_nonneg.mpr (nativeLabelMean_bounds i.val hz q.val).2
      · exact (nativeLabelMean_bounds i.val hz q.val).1
    have hchoose (q : ↥S) (c : Bool) : ∃ t : NativePurePolicy n,
      t∈treesWithin (↑S : Set NativeLabel) n ∧
      b q*(∑ i,(z i*π i q c)*nativeFullRisk i.val n t)≤∑ i,(z i*π i q c)*v q c i :=
      ih (b q) (v q c) (fun i => z i*π i q c) (fun i => mul_nonneg (hz0 i) (hp i q c)) (hv q c)
    choose T hT hTR using hchoose
    let P : ↥S → NativePurePolicy (n+1) := fun q => (q.val,T q false,T q true)
    have hP (q : ↥S) : P q ∈ treesWithin (↑S : Set NativeLabel) (n+1) :=
      ⟨q.property,hT q false,hT q true⟩
    have hb (q : ↥S) : 0≤b q := (nativeSequenceFeas_mass S G n (b q) (v q false) (hv q false)).1
    have hB (q : ↥S) : b q*(∑ i,z i*nativeFullRisk i.val (n+1) (P q))≤
        ∑ i,z i*((1-nativeLabelMean i.val q.val)*v q false i+nativeLabelMean i.val q.val*v q true i) := by
      have h0 := hTR q false
      have h1 := hTR q true
      change b q*(∑ i,z i*(1-nativeLabelMean i.val q.val)*nativeFullRisk i.val n (T q false))≤_ at h0
      change b q*(∑ i,z i*nativeLabelMean i.val q.val*nativeFullRisk i.val n (T q true))≤_ at h1
      have heq : (∑ i,z i*nativeFullRisk i.val (n+1) (P q))=
        (∑ i,z i*(1-nativeLabelMean i.val q.val)*nativeFullRisk i.val n (T q false))+
        (∑ i,z i*nativeLabelMean i.val q.val*nativeFullRisk i.val n (T q true)) := by
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        change z i*((1-nativeLabelMean i.val q.val)*nativeFullRisk i.val n (T q false)+
          nativeLabelMean i.val q.val*nativeFullRisk i.val n (T q true))=_
        ring
      rw [heq,mul_add]
      have heq' : (∑ i,z i*((1-nativeLabelMean i.val q.val)*v q false i+nativeLabelMean i.val q.val*v q true i)) =
        (∑ i,z i*(1-nativeLabelMean i.val q.val)*v q false i)+(∑ i,z i*nativeLabelMean i.val q.val*v q true i) := by
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi; ring
      rw [heq']
      simpa [π] using add_le_add h0 h1
    have hsum : ∑ q,b q*(∑ i,z i*nativeFullRisk i.val (n+1) (P q))≤∑ i,z i*r i := by
      calc
        _ ≤ ∑ q,∑ i,z i*((1-nativeLabelMean i.val q.val)*v q false i+nativeLabelMean i.val q.val*v q true i) :=
          Finset.sum_le_sum (fun q _ => hB q)
        _ = ∑ i,z i*(∑ q,((1-nativeLabelMean i.val q.val)*v q false i+nativeLabelMean i.val q.val*v q true i)) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hR i) (hz0 i))
    by_cases hza : a=0
    · let q : ↥S := Classical.choice inferInstance
      refine ⟨P q,hP q,?_⟩
      rw [hza,zero_mul]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hz0 i) (hr i).1)
    · obtain ⟨q,hq⟩ := weighted_choice b (fun q => ∑ i,z i*nativeFullRisk i.val (n+1) (P q))
        hb a _ (lt_of_le_of_ne ha (Ne.symm hza)) hs hsum
      exact ⟨P q,hP q,hq⟩

#print axioms native_sequence_Bayes
end
end O35Formal

