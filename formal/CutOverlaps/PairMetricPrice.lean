import CutOverlaps.PairMetricQuotient
import CutOverlaps.AbsoluteEquality
import CutOverlaps.FirstReport

/-! The quotient rate bounds the projected dimension with no
condition on orthogonal entropy. For the lower bound it suffices
to read the projected translation together with letter counts. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {V : Plane K}

theorem observable (inv : invariant s V) (n : ℕ) :
    ((productLabel (induced s c V) n).pair (Similarity.counts A n)).refines
      (Natural.word s (offsets c V) n) := by
  intro x y h
  apply (Natural.word_at _ _ _ _ _).mpr
  have e := (quotient_eq inv n y x).mp ((product_eq _ _ _ _).mp h.1) 0
  rw [affine_prefix inv,affine_prefix inv,map_zero] at e
  have counts := h.2
  rw [Similarity.counts_at] at counts
  change Similarity.tally n y = Similarity.tally n x at counts
  unfold Natural.reading Natural.localCell Natural.depth Affine.point
  rw [e,RatioMark.ratio_word,RatioMark.ratio_word,
    Similarity.scalars (fun a => (s a).ratio) n y,
    Similarity.scalars (fun a => (s a).ratio) n x,counts]

theorem quotient_lower (hp : p.Positive) (inv : invariant s V) :
    dim r (normalized norm V) p * Natural.chi p s ≤ rateOf (induced s c V) p := by
  have lim := (rate_limit (induced s c V) p).add (Similarity.negligible (Fintype.card A))
  rw [add_zero] at lim
  have target := Natural.mean_equation hp (dim_spec r (normalized norm V) p).pointwise
  refine le_of_tendsto_of_tendsto target lim (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [←add_div]
  exact div_le_div_of_nonneg_right
    ((entropy_two p (observable inv n)).trans (add_le_add le_rfl (Similarity.price p n)))
    (Nat.cast_nonneg n)

theorem top_rate (s : A → RatioMark K) (c : A → Space K) : rateOf (induced s c ⊤) p = 0 := by
  refine le_antisymm ?_ (ge_of_tendsto (rate_limit (induced s c ⊤) p)
    (Eventually.of_forall fun _ => div_nonneg
      (Cells.entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _)))
  refine le_of_tendsto_of_tendsto (rate_limit (induced s c ⊤) p)
    (Similarity.negligible (Fintype.card A)) (Eventually.of_forall ?_)
  intro n
  have h : (Similarity.counts A n).refines (productLabel (induced s c ⊤) n) := by
    intro x y _
    apply (product_eq _ _ _ _).mpr
    rw [quotient_eq inv_top]
    exact fun _ => (kills _ Submodule.mem_top).trans (kills _ Submodule.mem_top).symm
  exact div_le_div_of_nonneg_right
    ((entropy_refinement p h).trans (Similarity.price p n)) (Nat.cast_nonneg _)

theorem quotient_upper (inv : invariant s V) :
    rateOf (induced s c V) p ≤ actualRate p s (offsets c V) := by
  refine le_of_tendsto_of_tendsto (rate_limit _ p) (rate_limit _ p) (Eventually.of_forall ?_)
  exact fun n => div_le_div_of_nonneg_right (entropy_refinement p (quotient_cells inv n))
    (Nat.cast_nonneg _)

theorem marked_upper (inv : invariant s V) :
    actualRate p s (offsets c V) ≤ rateOf (induced s c V) p + rateOf s p := by
  refine le_of_tendsto_of_tendsto (rate_limit _ p)
    ((rate_limit (induced s c V) p).add (rate_limit s p)) (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [←add_div]
  exact div_le_div_of_nonneg_right (entropy_two p (marked_cells inv n)) (Nat.cast_nonneg _)


end CutOverlaps.Dictionary.MetricCode
