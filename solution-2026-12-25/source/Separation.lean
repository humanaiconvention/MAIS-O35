import NativePolicy
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination

open Set
namespace O35Formal
noncomputable section

/-- Finite-world Bayes separation with nonnegative prior weights.  At
arbitrarily small slack a single finitely randomized policy satisfies all
of the world's constraints, including any auxiliary cost coordinate.
No minimax theorem or existence of a least favorable prior is assumed. -/
theorem finite_prior_separation {I T : Type} [Fintype I] (R : T → I → ℝ)
    (target : I → ℝ)
    (hBayes : ∀ z : I → ℝ, (∀ i, 0 ≤ z i) → ∀ e : ℝ, 0 < e →
      ∃ t, (∑ i, z i*R t i) ≤ (∑ i, z i*target i)+e) :
    ∀ e : ℝ, 0 < e →
      ∃ S : Finset T, ∃ w : T → ℝ, (∀ t ∈ S, 0 ≤ w t) ∧
        (∑ t ∈ S,w t)=1 ∧ ∀ i, (∑ t ∈ S,w t*R t i) ≤ target i+e := by
  classical
  intro e he
  let O : Set (I → ℝ) := {x | ∀ i, x i < target i+e}
  let C : Set (I → ℝ) := convexHull ℝ (Set.range R)
  have hOC : Convex ℝ O := by
    intro x hx y hy a b ha hb hab i
    change a*x i+b*y i < target i+e
    have hxi : x i < target i+e := hx i
    have hyi : y i < target i+e := hy i
    by_cases hz : a=0
    · have h1 : b=1 := by linarith
      simpa only [hz,h1,zero_mul,one_mul,zero_add] using hyi
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
      have h1 := mul_lt_mul_of_pos_left hxi ha'
      have h2 := mul_le_mul_of_nonneg_left hyi.le hb
      have heq : a*(target i+e)+b*(target i+e)=target i+e := by rw [← add_mul,hab,one_mul]
      linarith
  have hOO : IsOpen O := by
    have heq : O = ⋂ i, {x : I → ℝ | x i < target i+e} := by ext x; simp [O]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i) continuous_const)
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hinter : (O ∩ C).Nonempty := by
    by_contra! hnone
    have hd : Disjoint O C := Set.disjoint_iff_inter_eq_empty.mpr hnone
    obtain ⟨f,γ,hfO,hfC⟩ := geometric_hahn_banach_open hOC hOO hC hd
    let z : I → ℝ := fun i => f (Pi.single i (1 : ℝ))
    have hlinear (x : I → ℝ) : f x = ∑ i, z i*x i := by
      have hxx : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      calc
        f x = f (∑ i, x i • Pi.single i (1 : ℝ)) := by rw [hxx]
        _ = ∑ i, z i*x i := by simp [map_sum,map_smul,smul_eq_mul,z,mul_comm]
    let base : I → ℝ := fun i => target i+e/2
    have hbO : base ∈ O := fun i => by dsimp [base]; linarith
    have hfb : f base < γ := hfO base hbO
    have hz : ∀ i, 0 ≤ z i := by
      intro i
      by_contra! hn
      let s : ℝ := (γ-f base+1)/(-z i)
      have hs : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      let x : I → ℝ := base-s • Pi.single i (1 : ℝ)
      have hx : x ∈ O := by
        intro j
        have h1 : 0 ≤ s * (Pi.single i (1 : ℝ) : I → ℝ) j := by
          apply mul_nonneg hs
          by_cases hj : j=i <;> simp [Pi.single_apply,hj,eq_comm]
        have h2 : base j < target j+e := hbO j
        change base j-s*(Pi.single i (1 : ℝ) : I → ℝ) j < target j+e
        linarith
      have hfx := hfO x hx
      have heq : f x = f base - s*z i := by
        dsimp [x,z]
        rw [map_sub,map_smul,smul_eq_mul]
      have hden : -z i ≠ 0 := by linarith
      have hsEq : s*(-z i)=γ-f base+1 := by
        exact div_mul_cancel₀ _ hden
      rw [heq] at hfx
      nlinarith
    have hL : (∑ i,z i*target i) ≤ f base := by
      rw [hlinear]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (by dsimp [base]; linarith) (hz i)
    let eta := (γ-f base)/2
    have heta : 0 < eta := by dsimp [eta]; linarith
    obtain ⟨t,ht⟩ := hBayes z hz eta heta
    have htC : R t ∈ C := subset_convexHull ℝ _ ⟨t,rfl⟩
    have hsep := hfC (R t) htC
    rw [hlinear] at hsep
    dsimp [eta] at ht
    linarith
  obtain ⟨x,hO,hC⟩ := hinter
  change x ∈ convexHull ℝ (Set.range R) at hC
  rw [convexHull_range_eq_exists_affineCombination] at hC
  obtain ⟨S,w,hw,hs,hx⟩ := hC
  refine ⟨S,w,hw,hs,?_⟩
  intro i
  have hxi : x i < target i+e := hO i
  have heq : (∑ t ∈ S,w t*R t i) = x i := by
    rw [Finset.affineCombination_eq_linear_combination S R w hs] at hx
    have hxi := congrArg (fun f : I → ℝ => f i) hx
    simpa [Finset.sum_apply,smul_eq_mul] using hxi
  linarith

#print axioms finite_prior_separation
end
end O35Formal

