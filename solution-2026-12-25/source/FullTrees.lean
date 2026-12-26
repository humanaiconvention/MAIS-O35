import NativeModel
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Tactic.FunProp

open Set Topology
namespace O35Formal
noncomputable section

/-- A pre-sampled complete pure tree of fixed binary depth.  Its labels
are selected before the world is known; the observed branch determines which
label is executed. -/
def FullTree (Q Y : Type) : ℕ → Type
  | 0 => Y
  | n+1 => Q × (FullTree Q Y n × FullTree Q Y n)

instance fullTreeTopology (Q Y : Type) [TopologicalSpace Q] [TopologicalSpace Y] :
    (n : ℕ) → TopologicalSpace (FullTree Q Y n)
  | 0 => inferInstanceAs (TopologicalSpace Y)
  | n+1 => by
    letI : TopologicalSpace (FullTree Q Y n) := fullTreeTopology Q Y n
    change TopologicalSpace (Q × (FullTree Q Y n × FullTree Q Y n))
    infer_instance

instance fullTreeT2 (Q Y : Type) [TopologicalSpace Q] [TopologicalSpace Y] [T2Space Q] [T2Space Y] :
    (n : ℕ) → T2Space (FullTree Q Y n)
  | 0 => inferInstanceAs (T2Space Y)
  | n+1 => by
    letI : T2Space (FullTree Q Y n) := fullTreeT2 Q Y n
    change T2Space (Q × (FullTree Q Y n × FullTree Q Y n))
    infer_instance

def fullToTree {Q Y : Type} : (n : ℕ) → FullTree Q Y n → Tree Q Y
  | 0,y => .leaf y
  | n+1,t => .read t.1 (fullToTree n t.2.1) (fullToTree n t.2.2)

def fullRisk {Q Y : Type} (p : Q → ℝ) (l : Y → ℝ) :
    (n : ℕ) → FullTree Q Y n → ℝ
  | 0,y => l y
  | n+1,t => (1-p t.1)*fullRisk p l n t.2.1+p t.1*fullRisk p l n t.2.2

theorem fullRisk_eq_tree {Q Y : Type} (p : Q → ℝ) (l : Y → ℝ) :
    ∀ n (t : FullTree Q Y n), fullRisk p l n t = risk p l (fullToTree n t) := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    simp [fullRisk,fullToTree,risk,ih]

theorem fullToTree_depth {Q Y : Type} :
    ∀ n (t : FullTree Q Y n), depth (fullToTree n t)=n := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    simp [fullToTree,depth,ih,Nat.add_comm]

theorem continuous_fullRisk {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y]
    (p : Q → ℝ) (l : Y → ℝ) (hp : Continuous p) (hl : Continuous l) :
    ∀ n, Continuous (fullRisk p l n) := by
  intro n
  induction n with
  | zero => exact hl
  | succ n ih =>
    change Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) =>
      (1-p t.1)*fullRisk p l n t.2.1+p t.1*fullRisk p l n t.2.2)
    have hq : Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) => p t.1) := hp.comp continuous_fst
    have ha : Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) => fullRisk p l n t.2.1) := ih.comp (continuous_fst.comp continuous_snd)
    have hb : Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) => fullRisk p l n t.2.2) := ih.comp (continuous_snd.comp continuous_snd)
    exact ((continuous_const.sub hq).mul ha).add (hq.mul hb)

def treesWithin {Q Y : Type} (F : Set Q) : (n : ℕ) → Set (FullTree Q Y n)
  | 0 => Set.univ
  | n+1 => F ×ˢ (treesWithin F n ×ˢ treesWithin F n)

theorem treesWithin_mono {Q Y : Type} {F G : Set Q} (h : F ⊆ G) :
    ∀ n, @treesWithin Q Y F n ⊆ treesWithin G n := by
  intro n
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    intro t ht
    exact ⟨h ht.1,ih ht.2.1,ih ht.2.2⟩

theorem treesWithin_compact {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y]
    [CompactSpace Y] (F : Set Q) (hF : IsCompact F) :
    ∀ n, IsCompact (@treesWithin Q Y F n) := by
  intro n
  induction n with
  | zero =>
    change IsCompact (Set.univ : Set Y)
    exact isCompact_univ
  | succ n ih => exact hF.prod (ih.prod ih)

def fairCost {Q Y : Type} (c : Q → ℝ) : (n : ℕ) → FullTree Q Y n → ℝ
  | 0,_ => 0
  | n+1,t => c t.1+(fairCost c n t.2.1+fairCost c n t.2.2)/2

theorem fairCost_nonneg {Q Y : Type} (c : Q → ℝ) (hc : ∀ q, 0 ≤ c q) :
    ∀ n (t : FullTree Q Y n), 0 ≤ fairCost c n t := by
  intro n
  induction n with
  | zero => intro t; norm_num [fairCost]
  | succ n ih =>
    intro t
    simp only [fairCost]
    linarith [hc t.1,ih t.2.1,ih t.2.2]

theorem continuous_fairCost {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y]
    (c : Q → ℝ) (hc : Continuous c) :
    ∀ n, Continuous (@fairCost Q Y c n) := by
  intro n
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) =>
      c t.1+(fairCost c n t.2.1+fairCost c n t.2.2)/2)
    have hq : Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) => c t.1) := hc.comp continuous_fst
    have ha : Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) => fairCost c n t.2.1) := ih.comp (continuous_fst.comp continuous_snd)
    have hb : Continuous (fun t : Q × (FullTree Q Y n × FullTree Q Y n) => fairCost c n t.2.2) := ih.comp (continuous_snd.comp continuous_snd)
    exact hq.add ((ha.add hb).div_const 2)

/-- Fair-bit occupation price controls every node in the whole tree, not
merely the most likely observed branch under a real world. -/
theorem fairCost_sublevel {Q Y : Type} (c : Q → ℝ) (hc : ∀ q, 0 ≤ c q) :
    ∀ n (t : FullTree Q Y n) (R : ℝ), 0 ≤ R → fairCost c n t ≤ R →
      t ∈ treesWithin {q | c q ≤ (2:ℝ)^n*R} n := by
  intro n
  induction n with
  | zero => intro t R hR ht; trivial
  | succ n ih =>
    intro t R hR ht
    have ha := fairCost_nonneg c hc n t.2.1
    have hb := fairCost_nonneg c hc n t.2.2
    have hq := hc t.1
    simp only [fairCost] at ht
    have hca : fairCost c n t.2.1 ≤ 2*R := by linarith
    have hcb : fairCost c n t.2.2 ≤ 2*R := by linarith
    have hroot : c t.1 ≤ R := by linarith
    have hpow : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
    have hr : R ≤ (2:ℝ)^(n+1)*R := by
      simpa using mul_le_mul_of_nonneg_right hpow hR
    have h2R : 0 ≤ 2*R := by linarith
    have hta := ih t.2.1 (2*R) h2R hca
    have htb := ih t.2.2 (2*R) h2R hcb
    have he : (2:ℝ)^n*(2*R)=(2:ℝ)^(n+1)*R := by rw [pow_succ]; ring
    rw [he] at hta htb
    exact ⟨le_trans hroot hr,hta,htb⟩

#print axioms fullRisk_eq_tree
#print axioms fullToTree_depth
#print axioms continuous_fullRisk
#print axioms treesWithin_mono
#print axioms treesWithin_compact
#print axioms fairCost_nonneg
#print axioms continuous_fairCost
#print axioms fairCost_sublevel
end
end O35Formal

