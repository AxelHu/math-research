import CutOverlaps.PairMetricMinimum
import CutOverlaps.QuotientFinal

/-! Simultaneous projection formulae for arbitrary stationary forward-cut
sources when the orthogonal product has sublinear Shannon entropy. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {ρ : A → ℝ} {U : A → Module.End ℝ (Space K)}
    {c : A → Space K} (pos : ∀ a, 0 < ρ a) (small : ∀ a, ρ a < 1)
    (iso : ∀ a x, ‖U a x‖ = ‖x‖)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem zero_strict (hp : p.Positive) (zero : rateOf U p = 0)
    (bounded : ∀ i, ‖c i‖ + ρ i ≤ 1) :
    strictCase (ClockRange.make (RatioMark.maps ρ U pos small iso) small)
      (c := c) bounded p := by
  let s := RatioMark.maps ρ U pos small iso
  let r := ClockRange.make s small
  have norm : Layout.normalized s c := bounded
  intro V v high
  cases isEmpty_or_nonempty K with
  | inl empty =>
    have eq : V = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by
      rw [finrank_top,finrank_euclideanSpace,Fintype.card_eq_zero]
      exact Nat.zero_le _)
    subst V
    rw [top_rate]
    exact mul_nonneg (nn r _ p) (positive_clock p r).le
  | inr live =>
    have mark := RatioMark.rate_maps p pos small iso zero
    have exactDim := (dim_spec r (normalized norm V) p).pointwise
    have gap := strict r norm p v high
    have rare := (image_result p r (normalized norm V) hp exactDim mark (fun _ => gap)).2
    have e : actualRate p s (offsets c V) =
        dim r (normalized norm V) p * Natural.chi p s :=
      Similarity.equality hp pos small iso (normalized norm V) zero exactDim rare
    exact (quotient_upper p v).trans_eq e

theorem zero_minimum (hp : p.Positive) (zero : rateOf U p = 0)
    (bounded : ∀ i, ‖c i‖ + ρ i ≤ 1) :
    minimum (ClockRange.make (RatioMark.maps ρ U pos small iso) small)
      (c := c) bounded p :=
  minimum_of_strict _ _ p hp (zero_strict pos small iso p hp zero bounded)


end CutOverlaps.Dictionary.MetricCode
