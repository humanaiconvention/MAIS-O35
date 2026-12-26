import FloorUpper
open Set MeasureTheory
namespace O35Formal
noncomputable section

theorem native_same_graph_radius_upper (lam δ ζ : ℝ) (u : Utility) (K : Set Model)
    (hlam : 0 ≤ lam) (r : ℝ) (hr : 0 ≤ r) (b : Bool)
    (hg : ∀ w : World lam δ ζ u K,w.truth.graph=graphOfBit b)
    (hdiam : ∀ w w' : World lam δ ζ u K,diam3 w.truth.theta w'.truth.theta ≤ 2*r) :
    nativeFeasible lam δ ζ u K r 0 := by
  classical
  obtain ⟨y,hy,hY⟩ := native_graph_center hlam r hr b (fun w w' _ _ => hdiam w w')
  let t : NativePurePolicy 0 := y
  let S : Finset (NativePurePolicy 0) := {t}
  have hp : ∀ v ∈ S, 0 ≤ (1:ℝ) := by intros; norm_num
  have hs : ∑ _ ∈ S,(1:ℝ)=1 := by simp [S]
  refine ⟨finiteLaw S (fun _ => 1) hp hs,?_⟩
  intro w
  unfold nativeExpectedRisk
  rw [finiteLaw_integral]
  change (∑ v ∈ ({t}:Finset (NativePurePolicy 0)),1*nativeFullRisk w 0 v) ≤ r
  rw [Finset.sum_singleton,one_mul]
  exact hY w (hg w)

#print axioms native_same_graph_radius_upper
end
end O35Formal
