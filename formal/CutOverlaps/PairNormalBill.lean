import CutOverlaps.PairNormalPlanes

/-! A conditional entropy identity at every length. The extra counts
needed to remove the scalar have the same cost under arbitrary conditioning. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable [MeasurableSpace A] (p : Process A)

theorem price_compare {X Y C : Cells (Path A)} (Z : Cells (Path A))
    (read : (Y.pair C).refines X) :
    entropy p.law univ X Z ≤ entropy p.law univ Y Z + entropyOf p C := by
  have le : ((Z.pair Y).pair C).refines X :=
    fun x y h => read x (show y ∈ _ from ⟨h.1.2,h.2⟩)
  have cost := (under_price p le).trans (conditional_le p _ _)
  have nn := entropy_nonneg p.law MeasurableSet.univ Y (Z.pair X)
  linarith only [cost,nn,balance p.law univ X Z Y]

theorem price_join {X Y F : Cells (Path A)} (left : F.refines X) (right : F.refines Y)
    (join : (Y.pair X).refines F) :
    entropy p.law univ X Y = entropyOf p F - entropyOf p Y := by
  have a := swap_cost p F Y
  rw [price_zero p right,add_zero] at a
  have e := balance p.law univ X Y F
  rw [price_zero p join,price_zero p
    (show (Y.pair F).refines X from fun x _ h => left x h.2)] at e
  linarith only [a,e]

variable [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem price_normal (l : invariant s L) (t : invariant s T) (sub : T ≤ L) (n : ℕ) :
    entropy p.law univ (productLabel (induced s c L) n)
      (productLabel (induced s c (T ⊔ Lᗮ)) n) =
    entropyOf p (productLabel (induced s c T) n) -
      entropyOf p (productLabel (induced s c (T ⊔ Lᗮ)) n) := by
  have v := inv_sup t (inv_orthogonal l)
  refine price_join p (quotient_order t l sub n) (quotient_order t v le_sup_left n) ?_
  have h := quotient_inf (c := c) v l n
  rwa [meet_normal sub] at h


end CutOverlaps.Dictionary.MetricCode
