import Sixfold
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

def modelBit (m : Model) : Bool := if m.graph=.xy then true else false

theorem modelBit_graph (m : Model) : graphOfBit (modelBit m)=m.graph := by
  cases h : m.graph <;> simp [modelBit,graphOfBit,h]

theorem graphOfBit_injective : Function.Injective graphOfBit := by
  intro a b h
  cases a <;> cases b <;> simp_all [graphOfBit]

theorem diam3_scale_nonneg (f g : Fin 3 → ℝ) (a : ℝ) (ha : 0≤a) :
    diam3 (fun k => a*f k) (fun k => a*g k)=a*diam3 f g := by
  have he (k : Fin 3) : |a*f k-a*g k|=a*|f k-g k| := by
    rw [←mul_sub,abs_mul,abs_of_nonneg ha]
  simp only [diam3,he]
  rw [mul_max_of_nonneg _ _ ha,mul_max_of_nonneg _ _ ha]

/-- The original physical MAX leaf cone, with unnormalized realization
mass a. Exactly the six physical faces and their pair couplings; no
restriction of the reported cube by the truth's lambda margin. -/
def sequenceLeafCone {I : Type} (m : I → Model) (a : ℝ) (w : Bool → ℝ) (t : I → ℝ) : Prop :=
  (∀ b,0≤w b) ∧ w false+w true=a ∧
    ∀ i j, (m i).graph=(m j).graph →
      2*a-(2-diam3 (m i).theta (m j).theta)*w (modelBit (m i))≤t i+t j

theorem sequenceLeafCone_realize {I : Type} (m : I → Model) (hm : ∀ i,physicalTruth (m i))
    (a : ℝ) (w : Bool → ℝ) (t : I → ℝ) (h : sequenceLeafCone m a w t) :
    ∃ y : Bool → NativeReportSpace, (∀ b,(y b).1=b) ∧
      ∀ i,w false*nativeReportLoss (m i) (y false)+w true*nativeReportLoss (m i) (y true)≤t i := by
  classical
  obtain ⟨hw,hs,hpair⟩ := h
  have hg (b : Bool) : ∃ y : Fin 3 → ℝ, (∀ k,0≤y k ∧ y k≤w b) ∧
      ∀ i,modelBit (m i)=b → a-w b+diam3 y (fun k => w b*(m i).theta k)≤t i := by
    let J := {i : I // modelBit (m i)=b}
    by_cases hJ : Nonempty J
    · letI : Nonempty J := hJ
      let θ : J → Fin 3 → ℝ := fun i => (m i.val).theta
      let τ : J → ℝ := fun i => t i.val-a+1
      have hp (i j : J) : 2-(2-diam3 (θ i) (θ j))*w b≤τ i+τ j := by
        have hj : (m i.val).graph=(m j.val).graph := by
          rw [←modelBit_graph (m i.val),←modelBit_graph (m j.val),i.property,j.property]
        have hh := hpair i.val j.val hj
        rw [i.property] at hh
        dsimp [θ,τ]; linarith
      obtain ⟨y,hy,hyt⟩ := (physical_pair_cone θ τ (w b) (hw b) (fun i k => hm i.val k)).1 hp
      refine ⟨y,hy,?_⟩
      intro i hi
      have hh := hyt (⟨i,hi⟩ : J)
      unfold scaledReportLoss at hh
      dsimp [θ,τ] at hh
      linarith
    · exact ⟨fun _ => 0,fun _ => ⟨le_refl _,hw b⟩,fun i hi => False.elim (hJ ⟨⟨i,hi⟩⟩)⟩
  choose v hv hvt using hg
  have hcoords (b : Bool) : ∃ z : Fin 3 → Set.Icc (0:ℝ) 1, ∀ k,w b*(z k:ℝ)=v b k := by
    by_cases hz : w b=0
    · refine ⟨fun _ => ⟨0,by norm_num⟩,?_⟩
      intro k
      have hh := (hv b k).2
      rw [hz] at hh ⊢
      linarith [(hv b k).1]
    · have hp : 0<w b := lt_of_le_of_ne (hw b) (Ne.symm hz)
      refine ⟨fun k => ⟨v b k/w b,div_nonneg (hv b k).1 hp.le,(div_le_one hp).2 (hv b k).2⟩,?_⟩
      intro k
      dsimp
      field_simp
  choose z hz using hcoords
  let y : Bool → NativeReportSpace := fun b => (b,z b)
  refine ⟨y,fun b => rfl,?_⟩
  intro i
  let b := modelBit (m i)
  have hgi : (m i).graph=graphOfBit b := (modelBit_graph (m i)).symm
  have he := hvt b i rfl
  have hscale : diam3 (v b) (fun k => w b*(m i).theta k)=
      w b*diam3 (m i).theta (fun k => (z b k:ℝ)) := by
    have hh : v b=(fun k => w b*(z b k:ℝ)) := funext (fun k => (hz b k).symm)
    rw [hh,diam3_scale_nonneg _ _ _ (hw b),diam3_symm (fun k => (z b k:ℝ)) _]
  rw [hscale] at he
  cases hb : b <;> simp [y,nativeReportLoss,physicalLoss,reportOf,hgi,hb,graphOfBit] at ⊢
  · rw [hb] at he
    unfold diam3 at he
    linarith
  · rw [hb] at he
    unfold diam3 at he
    linarith

#print axioms sequenceLeafCone_realize
end
end O35Formal

