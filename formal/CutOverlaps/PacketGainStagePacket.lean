import CutOverlaps.PacketGainStageProduct
import CutOverlaps.PacketGainStageDial
import CutOverlaps.PacketGainStageScale
import CutOverlaps.PacketGainStageReports

/-! The actual independent draw for the three-piece construction.
The link alphabet is arbitrary and can, in particular, carry
the two independent indices of a transverse cut. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Dictionary

namespace Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : I → Piece G) (H : Y → Piece G) (J : Γ → Piece G)

local notation "Z" => ((Clock.Dial t j × I) × Y × Γ)
local notation "ν" => Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) (Measure.prod ρ γ)


def packet (t j : ℕ) : ThreeSegment G :=
  CutOverlaps.History.Cylinder.three (((Clock.dialLaw t j).prod ξ).prod (ρ.prod γ)) d marks
    (fun z => Clock.dial G f g t j z.1.1) (fun z => L z.1.2) (middle H J)

local notation "N" => packet ρ γ ξ f g d marks L H J t j

theorem rate {X : Type} (idx : Γ → X) :
    Dictionary.price ρ id + entropy γ univ (label id) (label idx) ≤
      Dictionary.price (N).ν id := by
  change _ ≤ Dictionary.price ((ticket s).prod ν) id
  rw [independent_price (ticket s) ν,
    independent_price ((Clock.dialLaw t j).prod ξ) (ρ.prod γ),independent_price ρ γ]
  refine le_trans ?_ (le_add_of_nonneg_left (entropy_nonneg _ MeasurableSet.univ _ _))
  refine le_trans ?_ (le_add_of_nonneg_left (entropy_nonneg _ MeasurableSet.univ _ _))
  exact add_le_add le_rfl (conditional_le γ idx)

theorem earns {X : Type} {b₁ b₂ C₁ C₂ η θ : ℝ} (idx : Γ → X) (D : ℝ)
    (positive : 0 < b₁+b₂)
    (slack : η*(b₁+b₂)+(C₁+C₂) ≤ θ*n)
    (wide : (D-η)*b₁-C₁ ≤ Dictionary.price ρ id)
    (deep : (D-η)*b₂-C₂ ≤ entropy γ univ (label id) (label idx)) :
    ∃ η' : ℝ, η'*(b₁+b₂) ≤ θ*n ∧
      (D-η')*(b₁+b₂) ≤ Dictionary.price (N).ν id := by
  refine ⟨η+(C₁+C₂)/(b₁+b₂),?_,?_⟩
  · rw [add_mul,div_mul_cancel₀ _ positive.ne']
    exact slack
  rw [sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ positive.ne']
  refine le_trans ?_ (rate ρ γ ξ f g d marks L H J (t := t) (j := j) idx)
  linarith only [wide,deep]

end Stage
end DistinctPressure.PacketGain
