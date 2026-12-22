import CutOverlaps.PairNormalOrthogonal
import CutOverlaps.PairNormalBill

/-! Exact limit for the extra information in the normal rotation.
Only a polynomial number of count vectors is used in either direction. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


theorem normal_limit (l : invariant s L) (into : ∀ i, c i ∈ L) (t : invariant s T)
    (sub : T ≤ L) :
    Tendsto (fun n : ℕ => entropy p.law univ (productLabel (normalRotation l) n)
      (productLabel (induced s c (T ⊔ Lᗮ)) n) / n) atTop
      (𝓝 (rateOf (induced s c T) p - rateOf (induced s c (T ⊔ Lᗮ)) p)) := by
  have lim := (rate_limit (induced s c T) p).sub (rate_limit (induced s c (T ⊔ Lᗮ)) p)
  have small := Similarity.negligible (Fintype.card A)
  have lo := lim.sub small
  have hi := lim.add small
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ ?_
  · intro n
    dsimp only
    rw [←sub_div,←sub_div,← price_normal p l t sub n,normal_labels l into]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sub_le_iff_le_add.mpr
    exact (price_compare p _ (Similarity.determine
      (fun a => (s a).ratio) (normalRotation l) n)).trans
      (add_le_add le_rfl (Similarity.price p n))
  intro n
  dsimp only
  rw [←sub_div,←add_div,← price_normal p l t sub n,normal_labels l into]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (price_compare p _ (Similarity.recover (fun a => (s a).pos.ne')
    (normalRotation l) n)).trans (add_le_add le_rfl (Similarity.price p n))


end CutOverlaps.Dictionary.MetricCode
