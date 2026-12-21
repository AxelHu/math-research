import IrregularPins.SharpProfiles.Linear
import IrregularPins.SharpProfiles.Ramp

/-! The minimum for all real parameters in the stated regime, including the boundary values. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {d h q t : ℝ}

/-- An attaining profile. The low-slope branch allows full anticipation. -/
def extremizer (h q t : ℝ) : ℝ → ℝ :=
  if q ≤ alpha h*t then line t else ramp (steep h q) t

theorem attainment (P : Parameters d h q t) :
    Profile d t (extremizer h q t) ∧ T (extremizer h q t) d h q = sharp h q t := by
  unfold extremizer
  split
  next hs =>
    exact ⟨line_profile P,le_antisymm ((line_upper P hs).trans (le_max_right _ _))
      (sharp_lower P (line_profile P))⟩
  next hs =>
    have W := bend_params P (not_le.mp hs).le
    exact ⟨W.profile,le_antisymm (W.upper_score.trans (le_max_left _ _))
      (sharp_lower P W.profile)⟩

def possible (d h q t : ℝ) := {z | ∃ f, Profile d t f ∧ T f d h q = z}

/-- The value is an attained minimum. The supremum for each profile uses
all finite lists, with disjointness imposed only on the open intervals (a,b). -/
theorem optimum (P : Parameters d h q t) :
    IsLeast (possible d h q t) (sharp h q t) := by
  refine ⟨⟨extremizer h q t,(attainment P).1,(attainment P).2⟩,?_⟩
  rintro _ ⟨f,F,rfl⟩
  exact sharp_lower P F

theorem optimum_formula (hd : 2 ≤ h) (hh : h ≤ d) (hq : 0 < q)
    (hqh : q ≤ h-1) (hqt : q ≤ t) (ht : t ≤ d) :
    IsLeast {z | ∃ f, Profile d t f ∧ T f d h q = z}
      (max (((h-1)*t+q)/(h+1)) (max ((h-1)/h*t) (t-1))) :=
  optimum ⟨hd,hh,hq,hqh,hqt,ht⟩

/-- A strict test against every legal profile is exactly the numerical one. -/
theorem threshold (P : Parameters d h q t) (s : ℝ) :
    (∀ f, Profile d t f → d-s < T f d h q) ↔ d < s+sharp h q t := by
  constructor
  · intro h₀
    obtain ⟨f,F,hf⟩ := (optimum P).1
    linarith only [hf,h₀ f F]
  · intro hh f F
    exact lt_of_lt_of_le (by linarith only [hh]) (sharp_lower P F)

end SharpProfiles
