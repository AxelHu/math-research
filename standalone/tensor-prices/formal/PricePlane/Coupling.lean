module

public import PricePlane.Corners

/-!
# Comparing two arbitrary endpoint couplings

A centered table is Lipschitz with coordinate costs given by the radii
of the gap intervals. Draw independent samples from the two couplings.
At a coordinate of common marginal p the probability of disagreement
is 2p(1-p), at most one half. The resulting estimate is one quarter
of the sum of the full interval widths.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

variable {I : Type*} [DecidableEq I]

def bit (i : I) (x : Corner I) : ℝ := if x i then 1 else 0

def mismatch (i : I) (x y : Corner I) : ℝ := if x i = y i then 0 else 1

omit [DecidableEq I] in
theorem mismatch_eq (i : I) (x y : Corner I) :
    mismatch i x y = bit i x + bit i y - 2 * bit i x * bit i y := by
  unfold mismatch bit
  cases x i <;> cases y i <;> norm_num

private theorem one_flip {f : Table I} {r : I → ℝ}
    (h : ∀ i x, |gap f i x| ≤ r i) (i : I) (x y : Corner I) :
    f x - f (Function.update x i (y i)) ≤ r i * mismatch i x y := by
  have hx := abs_le.mp (h i x)
  have he : f (Function.update x i (x i)) = f x := by rw [Function.update_eq_self]
  unfold gap at hx
  unfold mismatch
  cases ha : x i <;> cases hb : y i <;> rw [ha] at he <;> simp <;> linarith

private theorem telescope {f : Table I} {r : I → ℝ}
    (h : ∀ i x, |gap f i x| ≤ r i) (s : Finset I) (x y : Corner I)
    (same : ∀ i ∉ s, x i = y i) :
    f x - f y ≤ ∑ i ∈ s, r i * mismatch i x y := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := funext fun i => same i (by simp)
    simp [he]
  | @insert i s hi ih =>
    let z := Function.update x i (y i)
    have hs : ∀ j ∉ s, z j = y j := by
      intro j hj
      by_cases hij : j = i
      · simp [z,hij]
      · rw [show z j = x j from Function.update_of_ne hij _ _]
        exact same j (by simp [hij,hj])
    have he : ∑ j ∈ s, r j * mismatch j z y = ∑ j ∈ s, r j * mismatch j x y := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : j ≠ i := by rintro rfl; contradiction
      simp [mismatch,z,hij]
    rw [Finset.sum_insert hi,← he,← sub_add_sub_cancel (f x) (f z) (f y)]
    exact add_le_add (one_flip h i x y) (ih z hs)

variable [Fintype I]

/-- A finite probability distribution on the endpoint choices. -/
structure Law (I : Type*) [DecidableEq I] [Fintype I] where
  weight : Corner I → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

def Law.mean (p : Law I) (f : Table I) : ℝ := ∑ x, p.weight x * f x

def marginal (p : Law I) (i : I) := p.mean (bit i)

theorem Law.mono (p : Law I) {f g : Table I} (h : f ≤ g) : p.mean f ≤ p.mean g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem Law.add (p : Law I) (f g : Table I) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp [mean,mul_add,Finset.sum_add_distrib]

theorem Law.sub (p : Law I) (f g : Table I) :
    p.mean (fun x => f x - g x) = p.mean f - p.mean g := by
  simp [mean,mul_sub,Finset.sum_sub_distrib]

theorem Law.scale (p : Law I) (b : ℝ) (f : Table I) :
    p.mean (fun x => b * f x) = b * p.mean f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Law.const (p : Law I) (b : ℝ) : p.mean (fun _ => b) = b := by
  rw [mean,← Finset.sum_mul,p.total,one_mul]

theorem Law.sum (p : Law I) (g : I → Table I) :
    p.mean (fun x => ∑ i, g i x) = ∑ i, p.mean (g i) := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_mismatch (p q : Law I) (hm : marginal p = marginal q) (i : I) :
    p.mean (fun x => q.mean (fun y => mismatch i x y)) =
      2 * marginal p i * (1 - marginal p i) := by
  have he (x : Corner I) : q.mean (fun y => mismatch i x y) =
      bit i x + marginal q i - (2 * marginal q i) * bit i x := by
    simp only [mismatch_eq,Law.sub,Law.add,Law.const,Law.scale,marginal]
    ring
  simp only [he,Law.sub,Law.add,Law.const,Law.scale,← hm]
  unfold marginal
  ring

def correction (a : I → ℝ) (x : Corner I) := ∑ i, a i * bit i x

theorem mean_correction (p : Law I) (a : I → ℝ) :
    p.mean (correction a) = ∑ i, a i * marginal p i := by
  rw [show correction a = (fun x => ∑ i, a i * bit i x) from rfl]
  rw [p.sum (fun i x => a i * bit i x)]
  exact Finset.sum_congr rfl fun i _ => p.scale _ _

theorem gap_correction (a : I → ℝ) (i : I) (x : Corner I) :
    gap (correction a) i x = -a i := by
  rw [gap,correction,correction,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [bit]
  · intro j _ hj
    simp [bit,hj]
  · simp

/-- The exact coupling loss, retaining the individual marginals. -/
theorem BoundedGaps.coupling {T : Table I} {a r : I → ℝ} (h : BoundedGaps T a r)
    (p q : Law I) (hm : marginal p = marginal q) :
    p.mean T - q.mean T ≤ ∑ i, r i * (2 * marginal p i * (1 - marginal p i)) := by
  let f (x : Corner I) := T x + correction a x
  have hf (i : I) (x : Corner I) : |gap f i x| ≤ r i := by
    have he : gap f i x = gap T i x + gap (correction a) i x := by
      unfold gap f
      ring
    rw [he,gap_correction,← sub_eq_add_neg]
    exact h i x
  have hs : p.mean (fun x => q.mean (fun y => f x - f y)) ≤
      p.mean (fun x => q.mean (fun y => ∑ i, r i * mismatch i x y)) := by
    apply p.mono
    intro x
    apply q.mono
    exact fun y => telescope hf _ x y (by simp)
  have hl : p.mean (fun x => q.mean (fun y => f x - f y)) = p.mean T - q.mean T := by
    simp only [Law.sub, Law.const, f, Law.add, mean_correction,hm]
    ring
  rw [hl] at hs
  refine hs.trans_eq ?_
  have hr (x : Corner I) : q.mean (fun y => ∑ i, r i * mismatch i x y) =
      ∑ i, r i * q.mean (fun y => mismatch i x y) := by
    rw [q.sum (fun i y => r i * mismatch i x y)]
    exact Finset.sum_congr rfl fun i _ => q.scale _ _
  simp only [hr]
  rw [p.sum (fun i x => r i * q.mean (fun y => mismatch i x y))]
  apply Finset.sum_congr rfl
  intro i _
  rw [p.scale,mean_mismatch p q hm]

theorem BoundedGaps.half_sum {T : Table I} {a r : I → ℝ} (h : BoundedGaps T a r)
    (p q : Law I) (hm : marginal p = marginal q) :
    p.mean T - q.mean T ≤ (∑ i, r i) / 2 := by
  refine (h.coupling p q hm).trans ?_
  rw [div_eq_mul_one_div, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hr := (abs_nonneg _).trans (h i (fun _ => false))
  refine mul_le_mul_of_nonneg_left ?_ hr
  linarith [sq_nonneg (marginal p i - 1/2)]

end PhasePrices.Plane
