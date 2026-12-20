import AnalyticOverlaps.GuardStep

/-! Joint tables and grouping identities. Statements on histories only
need to hold on paths of positive mass under the conditioned law. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset Real AnalyticOverlaps.Test

variable {Ω X Y U : Type*} [Fintype Ω] [DecidableEq X] [DecidableEq Y] [DecidableEq U]

lemma aggregate_apply (f : Ω → X) (w : Ω → ℝ) (x : X) :
    aggregate f w x = ∑ i, w i * (if f i = x then (1:ℝ) else 0) := by
  simp only [aggregate, sum_filter, mul_ite, mul_one, mul_zero]

lemma aggregate_comp [Fintype X] (f : Ω → X) (g : X → Y) (w : Ω → ℝ) :
    aggregate g (aggregate f w) = aggregate (g ∘ f) w := by
  funext y
  rw [aggregate_apply, aggregate_mul f w (fun x => if g x = y then (1:ℝ) else 0),
    aggregate_apply]
  rfl

lemma aggregate_congr (f g : Ω → X) (w : Ω → ℝ)
    (h : ∀ i, w i ≠ 0 → f i = g i) : aggregate f w = aggregate g w := by
  funext x
  rw [aggregate_apply, aggregate_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  rw [h i hi]

lemma aggregate_scale (f : Ω → X) (w : Ω → ℝ) (q : ℝ) :
    aggregate f (fun i => q * w i) = fun x => q * aggregate f w x := by
  funext x
  simp only [aggregate, mul_sum]

def joint (w : Ω → ℝ) (A : Ω → U) (Y : Ω → X) (u : U) (x : X) :=
  aggregate (fun i => (A i, Y i)) w (u,x)

lemma joint_nonneg {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Ω → U) (Y : Ω → X)
    (u : U) (x : X) : 0 ≤ joint w A Y u x :=
  aggregate_nonneg _ hw _

lemma joint_witness {w : Ω → ℝ} (A : Ω → U) (Y : Ω → X) {u : U} {x : X}
    (h : 0 < joint w A Y u x) : ∃ i, w i ≠ 0 ∧ A i = u ∧ Y i = x := by
  by_contra! hn
  apply h.ne'
  unfold joint aggregate
  refine sum_eq_zero fun i hi => ?_
  have he : (A i,Y i) = (u,x) := (mem_filter.mp hi).2
  by_contra hw
  exact hn i hw (Prod.mk.inj he).1 (Prod.mk.inj he).2

lemma joint_apply (w : Ω → ℝ) (A : Ω → U) (Y : Ω → X) (u : U) :
    joint w A Y u = aggregate Y (fun i => if A i = u then w i else 0) := by
  funext x
  simp only [joint, aggregate, sum_filter, Prod.mk.injEq]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : A i = u <;> simp [hi]

lemma joint_map [Fintype X] (w : Ω → ℝ) (A : Ω → U)
    (f : Ω → X) (g : X → Y) (u : U) :
    aggregate g (joint w A f u) = joint w A (g ∘ f) u := by
  rw [joint_apply, aggregate_comp, joint_apply]

lemma joint_previous [Fintype Y] (w : Ω → ℝ) (A : Ω → U)
    (f : Ω → X) (g : Ω → Y) (p : U → Y → X)
    (h : ∀ i, w i ≠ 0 → p (A i) (g i) = f i) :
    previous p (joint w A g) = joint w A f := by
  funext u
  unfold previous
  rw [joint_map, joint_apply, joint_apply]
  apply aggregate_congr
  intro i hi
  have he : A i = u := by
    by_contra he
    simp [he] at hi
  simp only [he, if_true] at hi
  simpa only [he, Function.comp_apply] using h i hi

lemma joint_marginal [Fintype U] (w : Ω → ℝ) (A : Ω → U) (Y : Ω → X) :
    marginal (joint w A Y) = aggregate Y w := by
  funext x
  unfold marginal
  simp_rw [joint_apply]
  unfold aggregate
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

/-- Each row may be coarsened by the same function of the past.
The tilted reference law is derived from the row marginals. -/
theorem fee_map [Fintype X] [Fintype Y] [Fintype U] {w : Ω → ℝ}
    (hw : ∀ i, 0 ≤ w i) (A : Ω → U) (f : Ω → X) (g : X → Y)
    {q : U → ℝ} (hq : ∀ u, 0 < q u) :
    fee (joint w A (g ∘ f)) q ≤ fee (joint w A f) q := by
  unfold fee
  refine sum_le_sum fun u _ => ?_
  have he := penalty_aggregate g (joint_nonneg hw A f u)
    (fun x => mul_nonneg (hq u).le (marginal_nonneg (joint_nonneg hw A f) x))
    (scale_support (hq u) (marginal_support (joint_nonneg hw A f) u))
  rw [aggregate_scale, joint_map, joint_marginal, aggregate_comp] at he
  rw [joint_marginal, joint_marginal]
  exact he

end AnalyticOverlaps.Guard
