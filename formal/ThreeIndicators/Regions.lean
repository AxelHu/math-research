import ThreeIndicators.Finite
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Seven disjoint membership regions and the six priority assignments. -/

noncomputable section
namespace ThreeIndicators
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {T U V : Set Ω}

def regions (μ : Measure Ω) (T U V : Set Ω) : Masses :=
  ⟨μ.real (T \ (U ∪ V)),μ.real (U \ (V ∪ T)),μ.real (V \ (T ∪ U)),
    μ.real ((U ∩ V) \ T),μ.real ((V ∩ T) \ U),μ.real ((T ∩ U) \ V),
    μ.real (T ∩ U ∩ V)⟩

theorem rotate_regions (μ : Measure Ω) (T U V : Set Ω) :
    (regions μ T U V).rotate = regions μ U V T := by
  have h : T ∩ U ∩ V = U ∩ V ∩ T := by
    rw [inter_assoc,inter_comm T]
  simp only [regions,Masses.rotate,h]

def priorityCost (μ : Measure Ω) (x y z : ℝ) (T U V : Set Ω) :=
  (x*μ.real T)^2 + (y*μ.real (U \ T))^2 + (z*μ.real (V \ (T ∪ U)))^2

structure Dominates (μ : Measure Ω) (D x y z : ℝ) (T U V : Set Ω) : Prop where
  ijk : priorityCost μ x y z T U V ≤ D
  ikj : priorityCost μ x z y T V U ≤ D
  jki : priorityCost μ y z x U V T ≤ D
  jik : priorityCost μ y x z U T V ≤ D
  kij : priorityCost μ z x y V T U ≤ D
  kji : priorityCost μ z y x V U T ≤ D

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem split_second (T U : Set Ω) (hV : MeasurableSet V) :
    μ.real (U \ T) = μ.real (U \ (V ∪ T)) + μ.real ((U ∩ V) \ T) := by
  have h₁ : (U \ T) \ V = U \ (V ∪ T) := by ext; simp [and_assoc,and_comm]
  have h₂ : (U \ T) ∩ V = (U ∩ V) \ T := by ext; simp [and_comm,and_left_comm]
  rw [← measureReal_diff_add_inter (μ := μ) (s := U \ T) hV,h₁,h₂]

theorem split_first (T : Set Ω) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    μ.real T = μ.real (T \ (U ∪ V)) + μ.real ((V ∩ T) \ U) +
      μ.real ((T ∩ U) \ V) + μ.real (T ∩ U ∩ V) := by
  rw [← measureReal_diff_add_inter (μ := μ) (s := T) hU,
    split_second μ U T hV,union_comm V U,inter_comm T V,add_assoc _ _ (μ.real (T ∩ U ∩ V)),
    measureReal_diff_add_inter hV]

theorem loads_regions (x y z : ℝ) (T : Set Ω) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    loads x y z (regions μ T U V) =
      ⟨x*μ.real T,y*μ.real (U \ T),z*μ.real (V \ T),x*μ.real (T \ (U ∪ V))⟩ := by
  rw [split_first μ T hU hV,split_second μ T U hV,split_second μ T V hU,union_comm U T,
    inter_comm V U]
  rfl

theorem covers_iff (D x y z : ℝ) (hT : MeasurableSet T)
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    assignmentBound D x y z (regions μ T U V) ↔ Dominates μ D x y z T U V := by
  simp only [assignmentBound,rotate_regions,loads_regions μ x y z T hU hV,
    loads_regions μ y z x U hV hT,loads_regions μ z x y V hT hU]
  constructor
  · intro h
    refine ⟨h.ijk,?_,h.jki,?_,h.kij,?_⟩
    · rw [priorityCost,union_comm T V]
      exact h.ikj
    · rw [priorityCost,union_comm U T]
      exact h.jik
    · rw [priorityCost,union_comm V U]
      exact h.kji
  · intro h
    refine ⟨h.ijk,?_,h.jki,?_,h.kij,?_⟩
    · simpa only [priorityCost,union_comm T V] using h.ikj
    · simpa only [priorityCost,union_comm U T] using h.jik
    · simpa only [priorityCost,union_comm V U] using h.kji

end ThreeIndicators
