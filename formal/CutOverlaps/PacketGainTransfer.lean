import CutOverlaps.PacketGainRecovery
import CutOverlaps.PacketGainRecord
import CutOverlaps.WordStitch

/-! A label of m old records inserted into a new packet can be
priced on the new first-record alphabet. The insertion map may have
arbitrarily large fibers. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ} {K : Set unitInterval}
    (ν : Measure A) [IsProbabilityMeasure ν] (r : Realized f segment Unit)

open Filter Phase TestGeometry Angles

variable {B V : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    (μ : Measure B) [IsProbabilityMeasure μ]

omit [Nonempty A] in
theorem inserted_price {m : ℕ} {π : B → Word A m}
    (mp : MeasurePreserving π μ (marginal (bernoulli ν) m)) (u : Word A m → V) :
    entropyOf (bernoulli ν) ((Dictionary.label u).read (measurable_block 0 m)) =
      entropy (independent μ) univ (symbol (u ∘ π)) (blank _) := by
  have e : trivialCells A = blank _ := Cells.ext (fun z => (blank_at z).symm)
  have h := read_entropy mp.measurable μ (Dictionary.label u) (blank _)
  rw [mp.map_eq] at h
  rw [entropyOf,e,symbol_price]
  exact (read_entropy (measurable_block 0 m) (independent ν) (Dictionary.label u)
    (blank _)).trans h.symm

universe b v

theorem transferred (sys : Interval f) {C : ℕ} (fast : exponent f (bernoulli ν) < C)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ Line.segment, ∀ {V : Type v} (u : Word A m → V),
      (∀ x y, u x = u y → dist (product f x z) (product f y z) ≤ period (C*m)) →
      ∀ {B : Type b} [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
        (μ : Measure B) [IsProbabilityMeasure μ] (π : B → Word A m),
       MeasurePreserving π μ (marginal (bernoulli ν) m) →
      m * (seen r).pointInfo (bernoulli ν) 1 ≤
        entropy (independent μ) univ (symbol (u ∘ π)) (blank _) + ε*m := by
  filter_upwards [recover_records r ν sys fast positive] with m h
  intro z hz V u known B _ _ _ μ _ π mp
  rw [← inserted_price ν μ mp u, first_info, ← prefix_info]
  refine h z hz _ ?_
  intro x y hy
  have eq : u (block 0 m y) = u (block 0 m x) := hy
  simpa only [read_product] using known _ _ eq.symm

end DistinctPressure.PacketGain
