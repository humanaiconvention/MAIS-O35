import SequenceBayes
open Set Finset Topology
namespace O35Formal
noncomputable section

def nativeSequenceSet {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) (n : ℕ) :
    Set (ℝ × (↥G → ℝ)) := {x | nativeSequenceFeas S G n x.1 x.2}

theorem native_sequence_compact {lam δ ζ : ℝ} {u : Utility} {K : Set Model}
    (S : Finset NativeLabel) (G : Finset (World lam δ ζ u K)) :
    ∀ n,IsCompact (nativeSequenceSet S G n) := by
  classical
  intro n
  induction n with
  | zero =>
    let E := (ℝ × (↥G → ℝ)) × (Bool → ℝ)
    let B : Set E := Set.Icc 0 1
    let C : Set E := {x | (∀ i,x.1.2 i≤x.1.1) ∧ x.2 false+x.2 true=x.1.1 ∧
      ∀ i j : ↥G,i.val.truth.graph=j.val.truth.graph →
      2*x.1.1-(2-diam3 i.val.truth.theta j.val.truth.theta)*x.2 (modelBit i.val.truth)≤x.1.2 i+x.1.2 j}
    have hB : IsCompact B := isCompact_Icc
    have hC : IsClosed C := by
      have heq : C = (⋂ i : ↥G, {x : E | x.1.2 i≤x.1.1}) ∩
        {x | x.2 false+x.2 true=x.1.1} ∩
        (⋂ i : ↥G, ⋂ j : ↥G, ⋂ (_ : i.val.truth.graph=j.val.truth.graph),
          {x : E | 2*x.1.1-(2-diam3 i.val.truth.theta j.val.truth.theta)*x.2 (modelBit i.val.truth)≤x.1.2 i+x.1.2 j}) := by
        ext x; simp [C,and_assoc]
      rw [heq]
      have ca : Continuous (fun x : E => x.1.1) := continuous_fst.comp continuous_fst
      have cr (i : ↥G) : Continuous (fun x : E => x.1.2 i) := (continuous_apply i).comp (continuous_snd.comp continuous_fst)
      have cw (b : Bool) : Continuous (fun x : E => x.2 b) := (continuous_apply b).comp continuous_snd
      refine ((isClosed_iInter (fun i => isClosed_le (cr i) ca)).inter
        (isClosed_eq ((cw false).add (cw true)) ca)).inter ?_
      exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ =>
        isClosed_le ((continuous_const.mul ca).sub (continuous_const.mul (cw (modelBit i.val.truth)))) ((cr i).add (cr j)))))
    have heq : nativeSequenceSet S G 0 = Prod.fst '' (B ∩ C) := by
      ext x
      constructor
      · intro hx
        obtain ⟨ha,ha1,hr,w,hw,hs,hpair⟩ := hx
        have hwb (b : Bool) : w b≤1 := by cases b <;> linarith [hw false,hw true]
        refine ⟨(x,w),⟨?_,?_⟩,rfl⟩
        · exact ⟨⟨⟨ha,fun i => (hr i).1⟩,hw⟩,⟨⟨ha1,fun i => (hr i).2.trans ha1⟩,hwb⟩⟩
        · exact ⟨fun i => (hr i).2,hs,hpair⟩
      · rintro ⟨⟨x,w⟩,⟨hB,hC⟩,rfl⟩
        obtain ⟨hlo,hhi⟩ := hB
        have hlo' : (0≤x.1 ∧ ∀ i,0≤x.2 i) ∧ ∀ b,0≤w b := hlo
        have hhi' : (x.1≤1 ∧ ∀ i,x.2 i≤1) ∧ ∀ b,w b≤1 := hhi
        obtain ⟨hr,hs,hpair⟩ := hC
        exact ⟨hlo'.1.1,hhi'.1.1,fun i => ⟨hlo'.1.2 i,hr i⟩,w,hlo'.2,hs,hpair⟩
    rw [heq]
    exact (hB.inter_right hC).image continuous_fst
  | succ n ih =>
    let E := (ℝ × (↥G → ℝ)) × ((↥S → ℝ) × (↥S → Bool → ↥G → ℝ))
    let B : Set E := Set.Icc 0 1
    let C : Set E := {x | (∀ i,x.1.2 i≤x.1.1) ∧ (∑ q,x.2.1 q)=x.1.1 ∧
      (∀ q c,(x.2.1 q,x.2.2 q c)∈nativeSequenceSet S G n) ∧
      ∀ i : ↥G,(∑ q : ↥S,((1-nativeLabelMean i.val q.val)*x.2.2 q false i+
        nativeLabelMean i.val q.val*x.2.2 q true i))≤x.1.2 i}
    have hB : IsCompact B := isCompact_Icc
    have hC : IsClosed C := by
      have heq : C=(⋂ i : ↥G,{x : E | x.1.2 i≤x.1.1}) ∩
        {x | (∑ q,x.2.1 q)=x.1.1} ∩
        (⋂ q : ↥S, ⋂ c : Bool,(fun x : E => (x.2.1 q,x.2.2 q c)) ⁻¹' nativeSequenceSet S G n) ∩
        (⋂ i : ↥G,{x : E | (∑ q : ↥S,((1-nativeLabelMean i.val q.val)*x.2.2 q false i+
          nativeLabelMean i.val q.val*x.2.2 q true i))≤x.1.2 i}) := by
        ext x; simp [C,and_assoc]
      rw [heq]
      refine (((isClosed_iInter (fun i => isClosed_le (by fun_prop) (by fun_prop))).inter
        (isClosed_eq (by fun_prop) (by fun_prop))).inter ?_).inter ?_
      · exact isClosed_iInter (fun q => isClosed_iInter (fun c => ih.isClosed.preimage (by fun_prop)))
      · exact isClosed_iInter (fun i => isClosed_le (by fun_prop) (by fun_prop))
    have heq : nativeSequenceSet S G (n+1)=Prod.fst '' (B∩C) := by
      ext x
      constructor
      · intro hx
        obtain ⟨ha,ha1,hr,b,v,hs,hv,hR⟩ := hx
        have hb (q : ↥S) := nativeSequenceFeas_mass S G n (b q) (v q false) (hv q false)
        have hv' (q : ↥S) (c : Bool) := nativeSequenceFeas_mass S G n (b q) (v q c) (hv q c)
        refine ⟨(x,b,v),⟨?_,?_⟩,rfl⟩
        · exact ⟨⟨⟨ha,fun i => (hr i).1⟩,⟨fun q => (hb q).1,fun q c i => ((hv' q c).2.2 i).1⟩⟩,
            ⟨⟨ha1,fun i => (hr i).2.trans ha1⟩,⟨fun q => (hb q).2.1,fun q c i => ((hv' q c).2.2 i).2.trans (hb q).2.1⟩⟩⟩
        · exact ⟨fun i => (hr i).2,hs,hv,hR⟩
      · rintro ⟨⟨x,b,v⟩,⟨hB,hC⟩,rfl⟩
        obtain ⟨hlo,hhi⟩ := hB
        have hlo' : (0≤x.1 ∧ ∀ i,0≤x.2 i) ∧ _ := hlo
        have hhi' : (x.1≤1 ∧ ∀ i,x.2 i≤1) ∧ _ := hhi
        obtain ⟨hr,hs,hv,hR⟩ := hC
        exact ⟨hlo'.1.1,hhi'.1.1,fun i => ⟨hlo'.1.2 i,hr i⟩,b,v,hs,hv,hR⟩
    rw [heq]
    exact (hB.inter_right hC).image continuous_fst

#print axioms native_sequence_compact
end
end O35Formal

