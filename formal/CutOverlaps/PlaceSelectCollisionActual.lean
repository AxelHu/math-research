import CutOverlaps.PlaceSelectCollisionTemplate
import CutOverlaps.PacketGainRowTable

/-! State the entropy inequality on the actual probability spaces,
even when the sampled records retain unobserved extra coordinates. -/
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

variable {r : Context φ I} (z : r.Reserve) {b : ℕ}
    {X : Type*} [Fintype X] (a : Target φ I M n X)
    {B : Type*}

open MeasureTheory Dictionary
open DistinctPressure.PacketGain (price_on_support productMass reported_eq)

omit [Nonempty A] in
theorem conditional_price {Y U L : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Fintype U]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : Y → U) {mass : U → ℝ}
    (law : ∀ x, ν.real (f ⁻¹' {x}) = mass x) (coarse : U → L) (report : U → B) :
    Cells.entropy ν univ (label (report ∘ f)) (label (coarse ∘ f)) =
      conditional mass coarse report := by
  have eq : label ((fun x => (coarse x, report x)) ∘ f) =
      (label (coarse ∘ f)).pair (label (report ∘ f)) := by
    apply Cells.ext
    intro x
    ext y
    exact (Prod.mk.injEq _ _ _ _).to_iff
  rw [conditional,← price_on_support ν f law,← price_on_support ν f law,
    Dictionary.price,Dictionary.price,eq,Dictionary.Shared.chain,Cells.pair_unit,add_sub_cancel_left]

theorem sampled [Nonempty X] {G J T Y : Type*} [Fintype G] [Fintype J]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    (live : 1 ≤ M) (hn : 0 < n)
    (long : Enough z M b) (slots : b*n ≤ l) (hd : 0 < d)
    (early : size z M*m ≤ t) (late : t ≤ u)
    (h : G → Pattern z.S d l) (e : G × Fill z d l ≃ J)
    (report : J → Row X d → B)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (total : ∑ g, q g = 1)
    {P : J → ℝ} (law : ∀ g w, P (e (g,w)) = q g * weights z d l w)
    (ok : ∀ g, 0 < q g → Accurate z a (h g) (fun w => report (e (g,w))) m t u)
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
  exact templates z a live hn long slots hd early late h e report hq total law ok hp ht

end CutOverlaps.History.Sets.Shield
