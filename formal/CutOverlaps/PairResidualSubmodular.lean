import CutOverlaps.PairResidualEntropy

/-! Exact quotient-rate submodularity without a spanning hypothesis
or a hypothesis on the orthogonal subgroup. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {V W : Plane K}

theorem inv_inf (v : invariant s V) (w : invariant s W) : invariant s (V ⊓ W) :=
  fun a x h => ⟨v a x h.1,w a x h.2⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem quotient_cells_iff (v : invariant s V) (n : ℕ) (x y : Path A) :
    y ∈ (productLabel (induced s c V) n).atPoint x ↔
      ∀ z, multiply (Affine.letter (RatioMark.linear s) c) n y z -
        multiply (Affine.letter (RatioMark.linear s) c) n x z ∈ V := by
  rw [product_eq,quotient_eq v]
  exact forall_congr' fun z => by rw [←kernel,map_sub,sub_eq_zero]

theorem quotient_order (v : invariant s V) (w : invariant s W) (le : V ≤ W) (n : ℕ) :
    (productLabel (induced s c V) n).refines (productLabel (induced s c W) n) := by
  intro x y h
  rw [quotient_cells_iff w]
  exact fun z => le ((quotient_cells_iff v n x y).mp h z)

theorem quotient_inf (v : invariant s V) (w : invariant s W) (n : ℕ) :
    ((productLabel (induced s c V) n).pair (productLabel (induced s c W) n)).refines
      (productLabel (induced s c (V ⊓ W)) n) := by
  intro x y h
  rw [quotient_cells_iff (inv_inf v w)]
  exact fun z => ⟨(quotient_cells_iff v n x y).mp h.1 z,
    (quotient_cells_iff w n x y).mp h.2 z⟩

theorem antitone_rate (v : invariant s V) (w : invariant s W) (le : V ≤ W) :
    rateOf (induced s c W) p ≤ rateOf (induced s c V) p := by
  refine le_of_tendsto_of_tendsto (rate_limit _ p) (rate_limit _ p) (Eventually.of_forall ?_)
  exact fun n => div_le_div_of_nonneg_right (entropy_refinement p (quotient_order v w le n))
    (Nat.cast_nonneg _)

theorem submodular_rate (v : invariant s V) (w : invariant s W) :
    rateOf (induced s c (V ⊓ W)) p + rateOf (induced s c (V ⊔ W)) p ≤
      rateOf (induced s c V) p + rateOf (induced s c W) p := by
  refine le_of_tendsto_of_tendsto ((rate_limit _ p).add (rate_limit _ p))
    ((rate_limit _ p).add (rate_limit _ p)) (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [←add_div,←add_div]
  exact div_le_div_of_nonneg_right (submodular_entropy p (quotient_inf v w n)
    (quotient_order v (inv_sup v w) le_sup_left n)
    (quotient_order w (inv_sup v w) le_sup_right n)) (Nat.cast_nonneg _)


end CutOverlaps.Dictionary.MetricCode
