import CutOverlaps.OddsSquare
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Translation and reflection of the threshold variable
are carried out separately on each atom. -/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps.Dictionary.Odds
open Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {C : Set Ω} {U V : Ω → ℝ}

def summand (μ : Measure Ω) (C : Set Ω) (U V : Ω → ℝ) (b : Bool) (x : Ω) (u : ℝ) :=
  μ.real C * (weight μ C x * flow μ C U V b x u)

def bill (μ : Measure Ω) (C : Set Ω) (U V : Ω → ℝ) (x : Ω) (t : ℝ) :=
  summand μ C U (-V) true x (t - U x) + summand μ C (-U) V false x (U x - t)

theorem atom_i (live : 0 < μ.real C) (ind : apart μ C U V) (x : Ω) :
    Integrable (bill μ C U V x) :=
  ((flow_i live (flip_right ind) true x).comp_sub_right (U x)).add
    ((flow_i live (flip_left ind) false x).comp_sub_left (U x))

theorem atom_area (live : 0 < μ.real C) (ind : apart μ C U V) (x : Ω) :
    (∫ t, bill μ C U V x t) = (∫ u, summand μ C U (-V) true x u) +
      ∫ u, summand μ C (-U) V false x u := by
  have first : Integrable (summand μ C U (-V) true x) := flow_i live (flip_right ind) true x
  have last : Integrable (summand μ C (-U) V false x) := flow_i live (flip_left ind) false x
  unfold bill
  rw [integral_add (first.comp_sub_right (U x)) (last.comp_sub_left (U x)),
    integral_sub_right_eq_self,integral_sub_left_eq_self]

theorem total (live : 0 < μ.real C) (ind : apart μ C U V) :
    (∫ t, ∑ x, bill μ C U V x t) ≤ 18*Real.sqrt (spread μ C U*spread μ C V) := by
  rw [integral_finset_sum _ (fun x _ => atom_i live ind x)]
  simp_rw [atom_area live ind]
  rw [sum_add_distrib,←integral_finset_sum _
    (fun x _ => (show Integrable (summand μ C U (-V) true x) (volume : Measure ℝ)
      from flow_i live (flip_right ind) true x)),
    ←integral_finset_sum _ (fun x _ => (show Integrable (summand μ C (-U) V false x) (volume : Measure ℝ)
      from flow_i live (flip_left ind) false x))]
  have first := integrated live (flip_right ind) true
  have last := integrated live (flip_left ind) false
  rw [neg_invariant] at first last
  simp only [summand,←mul_sum]
  exact (add_le_add first last).trans_eq (by ring)

end CutOverlaps.Dictionary.Odds
