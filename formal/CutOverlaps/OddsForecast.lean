import CutOverlaps.OddsContrast

/-! Move the threshold to the observed first coordinate.
The cost becomes a pair of nonnegative one-sided profiles. -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Odds

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (C : Set Ω)
    (U V : Ω → ℝ)

def profile (b : Bool) (z u : ℝ) :=
  if before b 0 u then root (μ.real C) (cdf μ C U b (z+u)) else 0

def flow (b : Bool) (x : Ω) (u : ℝ) :=
  profile μ C U b (U x) u * profile μ C V b (V x) u

theorem profile_nn (b : Bool) (z u : ℝ) : 0 ≤ profile μ C U b z u := by
  unfold profile
  split <;> [exact Real.sqrt_nonneg _;exact le_rfl]

theorem flow_nn (b : Bool) (x : Ω) (u : ℝ) : 0 ≤ flow μ C U V b x u :=
  mul_nonneg (profile_nn _ _ _ _ _ _) (profile_nn _ _ _ _ _ _)

theorem moves [MeasurableSingletonClass Ω] [Finite Ω] [IsFiniteMeasure μ] (t : ℝ) (x : Ω) :
    forecast μ C U V t x = flow μ C U (-V) true x (t-U x) +
      flow μ C (-U) V false x (U x-t) := by
  unfold forecast flow profile quote
  by_cases h : U x ≤ t
  · have a : before true 0 (t-U x) := (closed _ _).mpr (sub_nonneg.mpr h)
    have b : ¬before false 0 (U x-t) := by simp only [opened,sub_pos,not_lt.mpr h,not_false_eq_true]
    simp only [if_pos h,if_pos a,if_neg b,zero_mul,add_zero,
      show U x+(t-U x)=t by ring,Pi.neg_apply,show -V x + (t-U x) = t-(U x+V x) by ring]
  have a : ¬before true 0 (t-U x) := by simpa only [closed,sub_nonneg] using h
  have b : before false 0 (U x-t) := (opened _ _).mpr (sub_pos.mpr (not_le.mp h))
  have rev := complement μ C (-V) (t-(U x+V x))
  rw [neg_neg,show -(t-(U x+V x)) = V x+(U x-t) by ring] at rev
  simp only [if_neg h,if_neg a,if_pos b,zero_mul,zero_add,Pi.neg_apply,
    show -U x + (U x-t) = -t by ring,rev,complement]

end CutOverlaps.Dictionary.Odds
