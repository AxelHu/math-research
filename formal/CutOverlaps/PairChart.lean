import CutOverlaps.PairCocycle
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Differentiating a common analytic coordinate, including at
the two endpoints, forces the twist of every product to be constant. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open TestGeometry Components

variable {A : Type*} {f : A → ℝ → ℝ} {x y : ℝ}
    (q : Chart f) (s : Interval f) (h : Swap.Regular q.h)

include s h in
theorem Chart.letter_rule (i : A) (hx : x ∈ segment) :
    deriv (q.h ∘ f i) x = q.m i * deriv q.h x := by
  have k := h.compose (Swap.letter s i) (s.forward i)
  have lhs := (k.diff hx).hasDerivAt.sub_const (q.h (f i 0))
  have rhs := ((h.diff hx).hasDerivAt.sub_const (q.h 0)).const_mul (q.m i)
  have unique : UniqueDiffWithinAt ℝ segment x := uniqueDiffOn_Icc_zero_one _ hx
  apply UniqueDiffWithinAt.eq_deriv segment unique lhs.hasDerivWithinAt
  exact rhs.hasDerivWithinAt.congr_of_mem (q.affine i) hx

include s h in
theorem Chart.fixed_twist (i : A) (hx : x ∈ segment) :
    Swap.twist q.h (f i) x = Angles.radial (q.m i) := by
  unfold Swap.twist Swap.reading Angles.radial
  have live := abs_pos.mp (q.size i).1
  rw [q.letter_rule s h i hx,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr live) (norm_ne_zero_iff.mpr (h.nz _ hx)),
    add_div,add_sub_cancel_right]

include s h in
theorem Chart.word_twist [Nonempty A] {n : ℕ} (u : Word A n)
    (hx : x ∈ segment) (hy : y ∈ segment) :
    Swap.twist q.h (product f u) x = Swap.twist q.h (product f u) y := by
  let w := extend u
  suffices ∀ k : ℕ, ∀ a ∈ segment, ∀ b ∈ segment,
      Swap.twist q.h (composeMaps f k w) a = Swap.twist q.h (composeMaps f k w) b from
    this n x hx y hy
  intro k
  induction k with
  | zero =>
    intro a _ b _
    change Swap.twist q.h id a = Swap.twist q.h id b
    have zero (z : ℝ) : Swap.twist q.h id z = 0 := by
      simp [Swap.twist]
    rw [zero,zero]
  | succ k ih =>
    intro a ha b hb
    have pre := Swap.regular s (block 0 k w)
    rw [read_product] at pre
    have inv := compose_invariant s.forward k w
    have step {z : ℝ} := Swap.cocycle (x := z) h pre (Swap.letter s (w k)) inv
    rw [composeMaps,step ha (s.forward _ ha),step hb (s.forward _ hb),
      ih _ (s.forward _ ha) _ (s.forward _ hb),q.fixed_twist s h _ ha,q.fixed_twist s h _ hb]

end CutOverlaps.Line
