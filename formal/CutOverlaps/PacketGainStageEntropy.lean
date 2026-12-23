import CutOverlaps.SharedReading
import CutOverlaps.PacketGainStageLength

/-! Charge the conditional entropy of an arbitrary label on the
separated segment, regardless of how much the tags reveal. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Stage
variable {s : ℕ} [NeZero s] {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype Z] [Nonempty Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (d : Piece G) (marks : Fin s → Piece G) (A L M : Z → Piece G)
    {θ η width C R : ℝ}
local notation "T" => CutOverlaps.History.Cylinder.three ν d marks A L M

open Dictionary

variable {X U : Type*}

theorem information (g : Z → U) (p : Z → X) :
    entropy ν univ (label g) (label p) ≤ Dictionary.price (T).ν id := by
  have projection : MeasurePreserving Prod.snd ((ticket s).prod ν) ν :=
    ⟨measurable_snd,Measure.snd_prod⟩
  have lift : Dictionary.price ((ticket s).prod ν) (g ∘ Prod.snd) = Dictionary.price ν g := by
    have e := read_entropy projection.measurable ((ticket s).prod ν) (label g) (blank _)
    rw [projection.map_eq] at e
    exact e
  refine (entropy_mono ν MeasurableSet.univ _ (show (label p).refines (blank Z) from by
    intro z w _; rw [blank_at]; exact mem_univ _)).trans ?_
  change Dictionary.price ν g ≤ Dictionary.price ((ticket s).prod ν) id
  rw [← lift]
  exact Dictionary.Shared.monotone _ (show
      (label (id : Tickets s × Z → Tickets s × Z)).refines (label (g ∘ Prod.snd)) from
    fun _ _ same => congrArg (g ∘ Prod.snd) same) _

theorem pay (g : Z → U) (p : Z → X) (D : ℝ) (positive : 0 < width)
    (slack : η*width + C ≤ θ*n)
    (low : (D-η)*width-C ≤ entropy ν univ (label g) (label p)) :
    ∃ η' : ℝ, η'*width ≤ θ*n ∧ (D-η')*width ≤ Dictionary.price (T).ν id := by
  refine ⟨η+C/width,?_,?_⟩
  · rw [add_mul,div_mul_cancel₀ _ positive.ne']
    exact slack
  have eq : (D-(η+C/width))*width = (D-η)*width-C := by
    rw [sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ positive.ne']
  rw [eq]
  exact low.trans (information ν d marks A L M g p)

theorem pay_atoms (D : ℝ) (positive : 0 < width)
    (slack : η*width + C ≤ θ*n)
    (atoms : ∀ z, ν.real {z} ≤ (2:ℝ)^(-((D-η)*width-C))) :
    ∃ η' : ℝ, η'*width ≤ θ*n ∧ (D-η')*width ≤ Dictionary.price (T).ν id := by
  apply ThreeSegment.pay _ _ positive slack
  rintro ⟨j,z⟩
  change ((ticket s).prod ν).real {(j,z)} ≤ _
  rw [← singleton_prod_singleton,measureReal_prod_prod]
  exact (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one).trans (atoms z)

end Stage
end DistinctPressure.PacketGain
