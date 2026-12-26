import SequenceBayes
open Set Finset
namespace O35Formal
noncomputable section

theorem native_sequence_zero {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) :
    ∀ n,nativeSequenceFeas S G n 0 (fun _ => 0) := by
  intro n
  induction n with
  | zero =>
    refine ⟨le_refl _,by norm_num,fun i => by norm_num,fun _ => 0,?_⟩
    simp [sequenceLeafCone]
  | succ n ih =>
    exact ⟨le_refl _,by norm_num,fun _ => by norm_num,fun _ => 0,fun _ _ _ => 0,
      by simp,fun _ _ => ih,fun _ => by simp⟩

theorem native_sequence_mix {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K))
    (α β : ℝ) (hα : 0≤α) (hβ : 0≤β) (hab : α+β=1) :
    ∀ n (a b : ℝ) (r s : ↥G → ℝ),nativeSequenceFeas S G n a r → nativeSequenceFeas S G n b s →
      nativeSequenceFeas S G n (α*a+β*b) (fun i => α*r i+β*s i) := by
  intro n
  induction n with
  | zero =>
    intro a b r s h1 h2
    obtain ⟨ha,ha1,hr,w,hw,hs,hpair⟩ := h1
    obtain ⟨hb,hb1,hr',w',hw',hs',hpair'⟩ := h2
    refine ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left ha1 hα,mul_le_mul_of_nonneg_left hb1 hβ],
      fun i => ⟨add_nonneg (mul_nonneg hα (hr i).1) (mul_nonneg hβ (hr' i).1),by nlinarith [mul_le_mul_of_nonneg_left (hr i).2 hα,mul_le_mul_of_nonneg_left (hr' i).2 hβ]⟩,
      fun c => α*w c+β*w' c,fun c => add_nonneg (mul_nonneg hα (hw c)) (mul_nonneg hβ (hw' c)),by dsimp; nlinarith,?_⟩
    intro i j hij
    have hαp := mul_le_mul_of_nonneg_left (hpair i j hij) hα
    have hβp := mul_le_mul_of_nonneg_left (hpair' i j hij) hβ
    dsimp
    linarith
  | succ n ih =>
    intro a b r s h1 h2
    obtain ⟨ha,ha1,hr,w,v,hs,hv,hR⟩ := h1
    obtain ⟨hb,hb1,hr',w',v',hs',hv',hR'⟩ := h2
    refine ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left ha1 hα,mul_le_mul_of_nonneg_left hb1 hβ],
      fun i => ⟨add_nonneg (mul_nonneg hα (hr i).1) (mul_nonneg hβ (hr' i).1),by nlinarith [mul_le_mul_of_nonneg_left (hr i).2 hα,mul_le_mul_of_nonneg_left (hr' i).2 hβ]⟩,
      fun q => α*w q+β*w' q,fun q c i => α*v q c i+β*v' q c i,
      by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hs,hs'],fun q c => ih _ _ _ _ (hv q c) (hv' q c),?_⟩
    intro i
    have hEq : (∑ q : ↥S,((1-nativeLabelMean i.val q.val)*(α*v q false i+β*v' q false i)+
        nativeLabelMean i.val q.val*(α*v q true i+β*v' q true i))) =
        α*(∑ q : ↥S,((1-nativeLabelMean i.val q.val)*v q false i+nativeLabelMean i.val q.val*v q true i))+
        β*(∑ q : ↥S,((1-nativeLabelMean i.val q.val)*v' q false i+nativeLabelMean i.val q.val*v' q true i)) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq; ring
    change _≤α*r i+β*s i
    rw [hEq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hR i) hα) (mul_le_mul_of_nonneg_left (hR' i) hβ)

theorem native_sequence_pure {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K))
    (hlam : 0≤lam) (hz : 0≤ζ ∧ ζ<1/2) :
    ∀ n (t : NativePurePolicy n),t∈treesWithin (↑S : Set NativeLabel) n →
      nativeSequenceFeas S G n 1 (fun i => nativeFullRisk i.val n t) := by
  classical
  intro n
  induction n with
  | zero =>
    intro y hy
    let w : Bool → ℝ := fun b => if y.1=b then 1 else 0
    refine ⟨by norm_num,le_refl _,fun i => nativeFullRisk_bounds i.val hlam hz 0 y,w,?_⟩
    refine ⟨fun b => by dsimp [w]; split <;> norm_num,?_,?_⟩
    · cases h : y.1 <;> simp [w,h]
    · intro i j hij
      have h := physical_pair_loss i.val.truth j.val.truth (reportOf y) hij
      have heq : graphIndicator i.val.truth.graph (reportOf y)=w (modelBit i.val.truth) := by
        unfold graphIndicator w reportOf
        rw [←modelBit_graph i.val.truth]
        simp [graphOfBit_injective.eq_iff]
      rw [heq] at h
      simpa [nativeFullRisk,fullRisk,nativeReportLoss] using h
  | succ n ih =>
    intro t ht
    let q0 : ↥S := ⟨t.1,ht.1⟩
    let b : ↥S → ℝ := fun q => if q=q0 then 1 else 0
    let v : ↥S → Bool → ↥G → ℝ := fun q c i =>
      if q=q0 then (if c then nativeFullRisk i.val n t.2.2 else nativeFullRisk i.val n t.2.1) else 0
    refine ⟨by norm_num,le_refl _,fun i => nativeFullRisk_bounds i.val hlam hz (n+1) t,b,v,?_,?_,?_⟩
    · simp [b]
    · intro q c
      by_cases hq : q=q0
      · subst q
        cases c
        · simpa [b,v] using ih t.2.1 ht.2.1
        · simpa [b,v] using ih t.2.2 ht.2.2
      · simpa [b,v,hq] using native_sequence_zero S G n
    · intro i
      have heq (q : ↥S) :
        ((1-nativeLabelMean i.val q.val)*v q false i+nativeLabelMean i.val q.val*v q true i)=
          if q=q0 then nativeFullRisk i.val (n+1) t else 0 := by
        by_cases hq : q=q0
        · subst q
          simp [q0,v,nativeFullRisk,fullRisk]
        · simp [v,hq]
      simp_rw [heq]
      simp

#print axioms native_sequence_mix
#print axioms native_sequence_pure
end
end O35Formal

