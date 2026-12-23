import CutOverlaps.PacketGainGrid
import CutOverlaps.PacketGainAtoms
import CutOverlaps.PacketGainChain

/-! Actual numerical data of a packet law and its point reports.
A packet may have many spellings or repeated labels. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ} {K : Set unitInterval}
    (ν : Measure A) [IsProbabilityMeasure ν] (r : Realized f segment Unit)

def packet (slots : ℕ) (pos : 0 < slots) : Defect.Packet where
  slots := slots
  slots_pos := pos
  information := (seen r).pointInfo (bernoulli ν) 1
  lyapunov := exponent f (bernoulli ν)

theorem packet_bound (slots : ℕ) (pos : 0 < slots) (sys : Interval f)
    (compact : IsCompact K) (live : K.Nonempty)
    (forward : ∀ a, MapsTo (f a) (ambient K) (ambient K)) :
    (packet ν r slots pos).information ≤ (dimH K).toReal * (packet ν r slots pos).lyapunov :=
  (information_bound ν r sys compact live forward).2

variable {X : Type*} [Fintype X] (u : A → X)

omit [Nonempty A] in
theorem support_entropy {p : X → ℝ} (law : ∀ x, ν.real (u ⁻¹' {x}) = p x) :
    entropy (independent ν) univ (symbol u) (blank _) = CollisionSum.entropy p id := by
  rw [symbol_price]
  exact price_on_support ν u law id

omit [Fintype X] in
theorem single_gain (Y : Cells r.core) :
    entropy (independent ν) univ (symbol u) (blank _) -
      entropy (independent ν) univ (symbol u) ((seen r).read Y) ≤
        (seen r).pointInfo (bernoulli ν) 1 := by
  refine (base_cost (independent ν) _ (symbol_known u)).trans ?_
  have e : trivialCells A = blank _ := Cells.ext (fun z => (blank_at z).symm)
  rw [cmi,pair_unit,CutOverlaps.Observation.pointInfo,entropyOf,e]
  exact sub_le_sub_left ((seen r).alone_read (bernoulli ν) _ Y) _

theorem read_gain {p : X → ℝ} (law : ∀ x, ν.real (u ⁻¹' {x}) = p x)
    {loss : ℝ} {v : ℕ} (test :
      entropy (independent ν) univ (symbol u) (location r v) ≤ loss) :
    CollisionSum.entropy p id - loss ≤ (seen r).pointInfo (bernoulli ν) 1 := by
  rw [← support_entropy ν u law]
  exact (sub_le_sub_left test _).trans (single_gain ν r u (grid r.core v))

theorem single_target {α : Type*} [Monoid α] {S : Pressure.System α} {n v : ℕ}
    {p : α → ℝ} (target : A → Scale.Support S n)
    (law : ∀ x, ν.real (target ⁻¹' {x}) = Scale.law S n p x)
    {θ τ : ℝ} (posterior :
      entropy (independent ν) univ (symbol target) (location r v) ≤ θ * n + τ * n) :
    Pressure.entropy (S.maps n) p - θ * n - τ * n ≤ (seen r).pointInfo (bernoulli ν) 1 := by
  rw [← Scale.law_entropy, sub_sub]
  exact read_gain ν r target law posterior

end DistinctPressure.PacketGain
