import CutOverlaps.PlaceSelectCollisionBound

/-! The collision estimate on arbitrary finite probability spaces.
The two laws can be projections of larger records. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l t u M : ℕ}
omit [Fintype A]

variable {X : Type*} [Fintype X] {B : Type*}

namespace Plan
variable (W : Plan φ I M) (a : Target φ I M n X)

open MeasureTheory Dictionary
open DistinctPressure.PacketGain (productMass reported_eq)

theorem actual {T Y : Type*}
    [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] [Nonempty X] {G J : Type*} [Fintype G] [Fintype J]
    (live : 1 ≤ M) (hn : 0 < n) (slots : W.b*n ≤ l) (hd : 0 < d)
    (early : W.C*m ≤ t) (late : t ≤ u)
    (h : G → Pattern W.S d l) (e : G × W.Choices d l ≃ J)
    (report : J → Row X d → B)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (total : ∑ g, q g = 1)
    {P : J → ℝ} (law : ∀ g w, P (e (g,w)) = q g * W.mass d l w)
    (ok : ∀ g, 0 < q g → W.Valid a (h g) (fun w => report (e (g,w))) m t u)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1)
    (μ : Measure T) [IsProbabilityMeasure μ] (f : T → X)
    (base : ∀ x, μ.real (f ⁻¹' {x}) = p x)
    (ν : Measure Y) [IsProbabilityMeasure ν] (draw : Y → J × Row X d)
    (joint : ∀ y, ν.real (draw ⁻¹' {y}) = P y.1 * wordLaw p d y.2) :
    Cells.entropy μ univ (label (a.tag u ∘ f)) (label (a.tag t ∘ f)) ≤
      Cells.entropy ν univ (label ((fun x => report x.1 x.2) ∘ draw))
        (label ((fun x => (x.1,fun j => a.tag t (x.2 j))) ∘ draw)) / d +
      ((occupied (a.tag u):ℝ) - occupied (a.tag t)) * slack M n := by
  rw [conditional_price μ f base,conditional_price ν draw (mass := productMass P (wordLaw p d)) joint,
    reported_eq P _ (wordLaw_pos hp d) (fun y j => a.tag t (y j)) report]
  exact W.estimate a live hn slots hd early late h e report hq total law ok hp ht

end Plan

end CutOverlaps.History.Sets.Shield
