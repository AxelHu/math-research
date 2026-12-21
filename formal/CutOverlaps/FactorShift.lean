import CutOverlaps.FactorQuery

/-! A deterministic test position has the original word
law. Its ideal factor bill therefore has the same mean
at every position and for all offsets. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

variable {A E Ω X : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [MeasurableSpace X] [AddCommMonoid E]
    {p : Process A} (e : Experiment p Ω X)

omit [Nonempty A] [Fintype A] in
theorem seen_measurable (n : ℕ) (v : Ω) (i : ℕ) (w : Word A n) :
    MeasurableSet {z | seen e n v i z = w} :=
  ((measurable_block _ _).comp (e.source v).measurable) (measurableSet_singleton w)

omit [Nonempty A] in
theorem move (n : ℕ) (v : Ω) (i : ℕ) (F : Word A n → ℝ) :
    (∫ z, F (seen e n v i z) ∂e.law v) =
      ∫ x, F (block 0 n x) ∂p.law := by
  have mp := (shift_preserving p i).comp (e.source v)
  have meas : Measurable (fun x => F (block 0 n x)) :=
    (measurable_of_countable F).comp (measurable_block 0 n)
  rw [←mp.map_eq,integral_map mp.measurable.aemeasurable meas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  apply congrArg F
  funext k
  simp [seen,block,shift,add_comm]

theorem at_bill (f : A → AddMonoid.End E) (b t : ℕ) (v : Ω) (i : ℕ) :
    (∫ z, bill p f b t (seen e (t*b) v i z) ∂e.law v) =
      entropyOf p (record f b t) :=
  (move e _ v i _).trans (bill_mean _ _ _ _)

end CutOverlaps.Dictionary.Affine
