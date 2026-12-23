import CutOverlaps.PacketGainRowSampling
import CutOverlaps.SharedReading

/-! The report used in the collision argument is an actual finite
partition of packet paths. Any further record data invisible in its
template and target are integrated out with their true masses. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Angles

variable {A G X C V : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] (g : A → G) (u : A → X)
    {q : G → ℝ} {p : X → ℝ} {k : ℕ}

abbrev Table (G X : Type*) (k : ℕ) := (Fin k → G) × (Fin k → X)

def bins (w : Word A k) : Table G X k := (g ∘ w,u ∘ w)

def readTable (v : Table G X k → V) :=
  (Dictionary.label (v ∘ bins g u)).read (measurable_block 0 k)

theorem table_known (v : Table G X k → V) : (words A k).refines (readTable g u v) :=
  fun _ _ h => congrArg (v ∘ bins g u) h

variable [Fintype G] [Fintype X]

theorem table_price (law : Factors ν g u q p) (v : Table G X k → V) :
    entropy (Line.independent ν) univ (readTable g u v) (blank _) =
      CollisionSum.entropy (productMass (CollisionSum.wordLaw q k) (CollisionSum.wordLaw p k)) v := by
  let μ := (Line.independent ν).map (block 0 k)
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (measurable_block _ _).aemeasurable
  have actual (z : Table G X k) : μ.real (bins g u ⁻¹' {z}) =
      productMass (CollisionSum.wordLaw q k) (CollisionSum.wordLaw p k) z := by
    unfold μ
    rw [measureReal_def,
      Measure.map_apply (measurable_block _ _) (Set.toFinite _).measurableSet]
    exact arrays_mass ν g u law z
  rw [← price_on_support μ (bins g u) actual v]
  exact read_entropy (measurable_block 0 k) (Line.independent ν)
    (Dictionary.label (v ∘ bins g u)) (blank _)

theorem table_entropy (law : Factors ν g u q p) (positive : ∀ x, 0 < p x)
    (c : (Fin k → X) → C) (z : (Fin k → G) → (Fin k → X) → V) :
    entropy (Line.independent ν) univ (readTable g u (fun a => z a.1 a.2))
      (readTable g u (fun a => (a.1,c a.2))) =
      CollisionSum.reported (CollisionSum.wordLaw p k) (CollisionSum.wordLaw q k) c z := by
  let R : Table G X k → _ := fun a => (a.1,c a.2)
  let H : Table G X k → _ := fun a => z a.1 a.2
  have join : (readTable g u R).pair (readTable g u H) =
      readTable g u (fun a => (R a,H a)) := by
    apply Cells.ext
    intro x
    ext y
    exact (Prod.mk.injEq _ _ _ _).to_iff.symm
  rw [← reported_eq _ _ (CollisionSum.wordLaw_pos positive k),CollisionSum.conditional]
  change _ = CollisionSum.entropy _ (fun a => (R a,H a)) - CollisionSum.entropy _ R
  rw [← table_price ν g u law,← table_price ν g u law,← join,
    Dictionary.Shared.chain,pair_unit,add_sub_cancel_left]

end DistinctPressure.PacketGain
