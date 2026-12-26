import ShannonCounterexample
open Set Finset MeasureTheory
namespace O35Formal
noncomputable section

/-- Binary rank search over a sorted, padded list of public score centers.
The cut between two adjacent halves is their arithmetic midpoint. -/
def rankTree {Q : Type} (probe : ℝ→Q) (c : ℕ→ℝ) : (n lo : ℕ) → FullTree Q ℝ n
  | 0,lo => c lo
  | n+1,lo => (probe ((c (lo+2^n-1)+c (lo+2^n))/2),
      rankTree probe c n lo,rankTree probe c n (lo+2^n))

theorem absTransferRight (x a b s τ : ℝ) (hx : x ≤ a) (ha : a ≤ b)
    (hτ : 0 ≤ τ) (hs : (a+b)/2-τ ≤ s) :
    |s-b| ≤ |s-x|+2*τ := by
  by_cases h : b ≤ s
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (hx.trans (ha.trans h)))]
    linarith
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    linarith [(abs_le.mp (le_refl |s-x|)).2]

theorem absTransferLeft (x a b s τ : ℝ) (hx : b ≤ x) (ha : a ≤ b)
    (hτ : 0 ≤ τ) (hs : s ≤ (a+b)/2+τ) :
    |s-a| ≤ |s-x|+2*τ := by
  by_cases h : s ≤ a
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (h.trans (ha.trans hx)))]
    linarith
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]
    linarith [(abs_le.mp (le_refl |s-x|)).1]

/-- A comparison may choose either side within tolerance; outside tolerance
it is exact. The rank search incurs at most twice that tolerance per level,
without a confidence union-bound or a density assumption on occupied cells. -/
theorem rankTree_tolerance_bound {Q : Type} (p : Q→ℝ) (hp : ∀ q,0 ≤ p q ∧ p q ≤ 1)
    (probe : ℝ→Q) (c : ℕ→ℝ) (hc : Monotone c) (hcb : ∀ i, -1  ≤  c i ∧ c i  ≤  1) (s τ : ℝ) (hτ : 0 ≤ τ)
    (hleft : ∀ a, -1  ≤  a ∧ a  ≤  1 → s  <  a - τ → p (probe a) = 0)
    (hright : ∀ a, -1  ≤  a ∧ a  ≤  1 → a + τ  <  s → p (probe a) = 1) :
    ∀ (n lo i : ℕ), lo  ≤  i → i  <  lo + 2^n →
      fullRisk p (fun y => |s-y|) n (rankTree probe c n lo) ≤ |s-c i|+2*τ*n := by
  intro n
  induction n with
  | zero =>
    intro lo i hlo hi
    have he : i=lo := by simp at hi; omega
    rw [he]; simp [rankTree,fullRisk]
  | succ n ih =>
    intro lo i hlo hi
    let mid := lo+2^n
    let a := c (mid-1)
    let b := c mid
    let cut := (a+b)/2
    have h2 : 0 < 2^n := by positivity
    have hmid : lo < mid := by dsimp [mid]; omega
    have hhi : i < mid+2^n := by dsimp [mid]; rw [pow_succ] at hi; omega
    have hab : a ≤ b := hc (Nat.sub_le _ _)
    have hcutBound : -1  ≤  cut ∧ cut  ≤  1 := ⟨by dsimp [cut,a,b]; linarith [(hcb (mid-1)).1,(hcb mid).1],by dsimp [cut,a,b]; linarith [(hcb (mid-1)).2,(hcb mid).2]⟩
    have hlower : p (probe cut) < 1 →
      fullRisk p (fun y => |s-y|) n (rankTree probe c n lo) ≤ |s-c i|+2*τ*(n+1) := by
      intro hprob
      by_cases hiL : i < mid
      · have h := ih lo i hlo hiL
        push_cast
        nlinarith
      · have hiR : mid ≤ i := Nat.le_of_not_gt hiL
        have hs : s ≤ cut+τ := le_of_not_gt (fun h => (ne_of_lt hprob) (hright cut hcutBound h))
        have hh := ih lo (mid-1) (by omega) (by omega)
        have htransfer := absTransferLeft (c i) a b s τ (hc hiR) hab hτ hs
        change |s-c (mid-1)| ≤ |s-c i|+2*τ at htransfer
        push_cast; nlinarith
    have hupper : 0 < p (probe cut) →
      fullRisk p (fun y => |s-y|) n (rankTree probe c n mid) ≤ |s-c i|+2*τ*(n+1) := by
      intro hprob
      by_cases hiR : mid ≤ i
      · have h := ih mid i hiR hhi
        push_cast; nlinarith
      · have hiL : i < mid := Nat.lt_of_not_ge hiR
        have hs : cut-τ ≤ s := le_of_not_gt (fun h => (ne_of_gt hprob) (hleft cut hcutBound h))
        have hh := ih mid mid le_rfl (by omega)
        have htransfer := absTransferRight (c i) a b s τ (hc (by omega : i ≤ mid-1)) hab hτ hs
        change |s-c mid| ≤ |s-c i|+2*τ at htransfer
        push_cast; nlinarith
    change (1-p (probe cut))*fullRisk p (fun y => |s-y|) n (rankTree probe c n lo)+
      p (probe cut)*fullRisk p (fun y => |s-y|) n (rankTree probe c n mid) ≤ _
    push_cast
    by_cases hp0 : p (probe cut)=0
    · have hh := hlower (by rw [hp0]; norm_num)
      simpa [hp0] using hh
    · by_cases hp1 : p (probe cut)=1
      · have hh := hupper (by rw [hp1]; norm_num)
        simpa [hp1] using hh
      · have h0 := hlower (lt_of_le_of_ne (hp _).2 hp1)
        have h1 := hupper (lt_of_le_of_ne (hp _).1 (Ne.symm hp0))
        have hh0 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (hp (probe cut)).2)
        have hh1 := mul_le_mul_of_nonneg_left h1 (hp (probe cut)).1
        push_cast at hh0 hh1
        nlinarith

/-- Original rational probes provide a uniformly tolerant deterministic
comparison at zero regret and zero flip noise. -/
theorem native_tolerant_probe (lam : ℝ) (u : Utility) (hu : utilityAdmissible lam u)
    (hlam : 0 < lam) (K : Set Model) (q : Query) (τ : ℝ) (hτ : 0 < τ) :
    ∃ probe : ℝ→NativeLabel,∀ w : World lam 0 0 u K,∀ c : ℝ,
      -1 ≤ c ∧ c ≤ 1 →
      (queryScore (gap u) w.truth q < c-τ → nativeLabelMean w (probe c)=0) ∧
      (c+τ < queryScore (gap u) w.truth q → nativeLabelMean w (probe c)=1) := by
  classical
  let a0 := lam/(1+lam)
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have hcut : ∀ c : ℝ, -1 ≤ c ∧ c ≤ 1 → ∃ q' : Query,∃ a : ℝ,a0 ≤ a ∧
      ∀ m : Model,physicalTruth m →
        |queryScore (gap u) m q'-a*(queryScore (gap u) m q-c)| ≤ a0*τ :=
    fun c hc => native_anchor_cut lam u hu hlam q c (a0*τ) hc (mul_pos ha0 hτ)
  choose query coeff hcoeff hbound using hcut
  let probe := fun c : ℝ => if hc : -1 ≤ c ∧ c ≤ 1 then some (query c hc) else none
  refine ⟨probe,?_⟩
  intro w c hc
  rw [show probe c=some (query c hc) by simp [probe,hc]]
  have hw := hbound c hc w.truth (admissible_truth lam w.truth hlam.le w.margin)
  have ha : 0 < coeff c hc := ha0.trans_le (hcoeff c hc)
  rw [abs_le] at hw
  constructor
  · intro hs
    have hsign : queryScore (gap u) w.truth (query c hc) < 0 := by
      have hh := mul_le_mul_of_nonneg_right (hcoeff c hc) hτ.le
      nlinarith [mul_pos ha (show 0 < c-τ-queryScore (gap u) w.truth q by linarith)]
    have h0 := w.legal (query c hc)
    let b := queryScore (gap u) w.truth (query c hc)
    change regret b (w.clean (query c hc)) ≤ 0 at h0
    have hb : b < 0 := hsign
    unfold regret at h0
    rw [max_eq_right hb.le,max_eq_left (neg_nonneg.mpr hb.le),zero_mul,zero_add] at h0
    have hp := w.probability (query c hc)
    have hzero : w.clean (query c hc)=0 := by nlinarith [mul_nonneg (neg_nonneg.mpr hb.le) hp.1]
    change corrupt 0 (w.clean (query c hc))=0
    rw [hzero]; norm_num [corrupt]
  · intro hs
    have hsign : 0 < queryScore (gap u) w.truth (query c hc) := by
      have hh := mul_le_mul_of_nonneg_right (hcoeff c hc) hτ.le
      nlinarith [mul_pos ha (show 0 < queryScore (gap u) w.truth q-c-τ by linarith)]
    have h0 := w.legal (query c hc)
    let b := queryScore (gap u) w.truth (query c hc)
    change regret b (w.clean (query c hc)) ≤ 0 at h0
    have hb : 0 < b := hsign
    unfold regret at h0
    rw [max_eq_left hb.le,max_eq_right (neg_nonpos.mpr hb.le),zero_mul,add_zero] at h0
    have hp := w.probability (query c hc)
    have hone : w.clean (query c hc)=1 := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hp.2)]
    change corrupt 0 (w.clean (query c hc))=1
    rw [hone]; norm_num [corrupt]

/-- Restricting probe correctness to the actual midpoint cuts is enough. We
extend correctness outside the physical cut range using private constant
branch probabilities in the proof, which agree on all executed nodes. -/
theorem rankTree_midpoints_bounded {Q : Type} (probe : ℝ→Q) (c : ℕ→ℝ) (hc : ∀ i,-1 ≤ c i ∧ c i ≤ 1)
    (r : ℝ→Q) (he : ∀ a,-1 ≤ a ∧ a ≤ 1 → probe a=r a) :
    ∀ n lo,rankTree probe c n lo=rankTree r c n lo := by
  intro n
  induction n with
  | zero => intro lo; rfl
  | succ n ih =>
    intro lo
    simp only [rankTree,ih]
    have h := he ((c (lo+2^n-1)+c (lo+2^n))/2) ⟨by linarith [(hc (lo+2^n-1)).1,(hc (lo+2^n)).1],
      by linarith [(hc (lo+2^n-1)).2,(hc (lo+2^n)).2]⟩
    rw [h]

/-- One public zero-regret noiseless rank tree works for every persistent
legal table on an arbitrary locus, including uncertain comparisons at ties. -/
theorem native_rank_score_search (lam : ℝ) (u : Utility) (hu : utilityAdmissible lam u)
    (hlam : 0 < lam) (K : Set Model) (q : Query) (τ : ℝ) (hτ : 0 < τ)
    (c : ℕ → ℝ) (hc : Monotone c) (hcb : ∀ i, -1 ≤ c i ∧ c i ≤ 1)
    (n : ℕ) :
    ∃ t : FullTree NativeLabel ℝ n, ∀ w : World lam 0 0 u K, ∀ i : ℕ, i < 2^n →
      fullRisk (nativeLabelMean w) (fun y => |queryScore (gap u) w.truth q-y|) n t
        ≤ |queryScore (gap u) w.truth q-c i|+2*τ*n := by
  obtain ⟨probe,hprobe⟩ := native_tolerant_probe lam u hu hlam K q τ hτ
  refine ⟨rankTree probe c n 0,?_⟩
  intro w i hi
  exact rankTree_tolerance_bound (nativeLabelMean w) (nativeLabelMean_bounds w (by norm_num))
    probe c hc hcb _ τ hτ.le
    (fun a ha => (hprobe w a ha).1) (fun a ha => (hprobe w a ha).2)
    n 0 i (Nat.zero_le _) (by simpa using hi)

#print axioms native_rank_score_search

#print axioms absTransferRight
#print axioms absTransferLeft
#print axioms rankTree_tolerance_bound
#print axioms native_tolerant_probe
#print axioms rankTree_midpoints_bounded
end
end O35Formal
