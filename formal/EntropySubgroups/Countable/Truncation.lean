import EntropySubgroups.Countable.TruncDoubling
import EntropySubgroups.Countable.UniformGap

/-!
# Common coordinate cuts for separation and doubling

A rectangular restriction conditions each coordinate separately. Reindex
both the full signal and its quotient by the same box equivalence. Together
with `cut_doubling_tendsto`, this allows the finite packing bounds to use
one fixed sequence of input laws.
-/

noncomputable section

open Finset Filter Real
open scoped Topology
open EntropyIncrements.Gauss

namespace EntropySubgroups

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  {w : ∀ i, Ω i → ℝ} {s : ∀ i, ℕ → Finset (Ω i)} {G : Type*} [AddCommGroup G]

theorem trunc_box_gap (w : ∀ i, Ω i → ℝ) (s : ∀ i, ℕ → Finset (Ω i))
    (n : ℕ) (X : ∀ i, Ω i → G) (V : AddSubgroup G) :
    subgroupGap (cutWeight (weight w) (box s n)) (fun a => Cover.Y X a.1) V =
      subgroupGap (weight (fun i => cutWeight (w i) (s i n)))
        (Cover.Y (fun i (x : ↥(s i n)) => X i x.1)) V := by
  unfold subgroupGap
  rw [trunc_entropy_reindex (boxEquiv s n), trunc_entropy_reindex (boxEquiv s n)]
  simp only [cutWeight, box_cutWeight]
  rfl

/-- The threshold in `n` is uniform over all finite subgroups of the
ambient group. The cardinalities of those subgroups need not be bounded. -/
theorem cut_eventually_separated (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (hmono : ∀ i, Monotone (s i)) (hcover : ∀ i x, ∃ n, x ∈ s i n)
    (X : ∀ i, Ω i → G) {d ε : ℝ} (hAway : Away (weight w) (Cover.Y X) d) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Separated (weight (fun i => cutWeight (w i) (s i n)))
      (Cover.Y (fun i (x : ↥(s i n)) => X i x.1)) (d - ε) := by
  have h := cut_single_eventually_separated (weight_pos hw) (weight_hasSum hw hs)
    (weight_entropy_summable hw hs he) (box_mono hmono) (box_cover hmono hcover)
    (Cover.Y X) hAway hε
  filter_upwards [h] with n hn
  intro V hV
  rw [← trunc_box_gap w s n X V]
  exact hn V hV

end EntropySubgroups
