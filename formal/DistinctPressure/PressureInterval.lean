import DistinctPressure.PressureLipschitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.UnitInterval

/-! Intrinsic derivative norms of the restricted self-maps. The proof
also covers both endpoints by taking slopes within the closed interval.
The differentiable extensions need only agree on the interval. -/

noncomputable section
namespace DistinctPressure.Pressure.Interval
open Set Filter
open scoped Topology

structure Extends (g : unitInterval → unitInterval) (f : ℝ → ℝ) : Prop where
  agrees : ∀ x : unitInterval, (g x : ℝ) = f x
  diff : ∀ x ∈ unitInterval, DifferentiableAt ℝ f x

namespace Extends
variable {g : unitInterval → unitInterval} {f : ℝ → ℝ} (h : Extends g f)
include h

theorem secant_of_lt {x y : unitInterval} (hxy : (x : ℝ) < y) :
    ∃ z : unitInterval, dist (g y) (g x) = |deriv f z| * dist y x := by
  have hs : Icc (x : ℝ) y ⊆ unitInterval := Icc_subset_Icc x.property.1 y.property.2
  have hd : DifferentiableOn ℝ f (Icc (x : ℝ) y) :=
    fun z hz => (h.diff z (hs hz)).differentiableWithinAt
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hxy hd.continuousOn
    (hd.mono Ioo_subset_Icc_self)
  refine ⟨⟨z, hs (Ioo_subset_Icc_self hz)⟩, ?_⟩
  change dist (g y) (g x) = |deriv f z| * dist y x
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, h.agrees, h.agrees, he,
    abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hxy.ne'))]

theorem secant (x y : unitInterval) :
    ∃ z : unitInterval, dist (g x) (g y) = |deriv f z| * dist x y := by
  rcases lt_trichotomy (x : ℝ) y with hxy | hxy | hxy
  · rw [dist_comm (g x), dist_comm x]
    exact h.secant_of_lt hxy
  · have he : x = y := Subtype.ext hxy
    exact ⟨x, by simp [he]⟩
  · exact h.secant_of_lt hxy

theorem compose {b : unitInterval → unitInterval} {u : ℝ → ℝ} (k : Extends b u) :
    Extends (g ∘ b) (f ∘ u) where
  agrees x := by simp only [Function.comp_apply, h.agrees, k.agrees]
  diff x hx := by
    have hm : u x ∈ unitInterval := by
      rw [← show ((b ⟨x, hx⟩ : unitInterval) : ℝ) = u x from k.agrees ⟨x, hx⟩]
      exact (b ⟨x, hx⟩).property
    exact (h.diff _ hm).comp x (k.diff x hx)

end Extends

/-- The derivative is defined from the restricted map alone. The
arbitrary values off the interval have no role in this definition. -/
def withinSlope (g : LipEnd unitInterval) (x : unitInterval) : ℝ :=
  derivWithin (fun y : ℝ => if hy : y ∈ unitInterval then
    (g • (⟨y, hy⟩ : unitInterval) : unitInterval).val else 0) unitInterval x

def derivativeNorm (g : LipEnd unitInterval) : ℝ :=
  sSup (Set.range fun x : unitInterval => |withinSlope g x|)

namespace Extends
variable {g : LipEnd unitInterval} {f : ℝ → ℝ}
  (h : Extends (fun x => g • x) f)
include h

theorem within_eq (x : unitInterval) : withinSlope g x = deriv f x := by
  let F := fun y : ℝ => if hy : y ∈ unitInterval then
    (g • (⟨y, hy⟩ : unitInterval) : unitInterval).val else 0
  have he : ∀ y ∈ unitInterval, F y = f y := by
    intro y hy
    simp only [F, dif_pos hy]
    exact h.agrees ⟨y, hy⟩
  have hd := (h.diff x x.property).hasDerivAt.hasDerivWithinAt.congr he (he x x.property)
  exact hd.derivWithin (uniqueDiffOn_Icc_zero_one x x.property)

theorem deriv_le (x : unitInterval) : |deriv f x| ≤ LipEnd.scale g := by
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp
    ((h.diff x x.property).hasDerivAt.hasDerivWithinAt (s := unitInterval))
  haveI := accPt_principal_iff_nhdsWithin.mp
    (uniqueDiffOn_Icc_zero_one x x.property).accPt
  apply le_of_tendsto hlim.abs
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyx : y ≠ (x : ℝ) := hy.2
  have hdist := LipEnd.dist_le g (⟨y, hy.1⟩ : unitInterval) x
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, h.agrees, h.agrees] at hdist
  rw [slope_def_field, abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hyx))).mpr hdist

theorem scale_eq : LipEnd.scale g = derivativeNorm g := by
  have hub : LipEnd.scale g ∈ upperBounds
      (Set.range fun x : unitInterval => |withinSlope g x|) := by
    rintro _ ⟨x, rfl⟩
    simpa only [h.within_eq] using h.deriv_le x
  have hl : ∀ x : unitInterval, |deriv f x| ≤ derivativeNorm g := by
    intro x
    rw [← h.within_eq]
    exact le_csSup ⟨_, hub⟩ ⟨x, rfl⟩
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) hub)
  apply LipEnd.scale_le ((abs_nonneg _).trans (hl 0))
  intro x y
  obtain ⟨z, hz⟩ := h.secant x y
  exact hz.le.trans (mul_le_mul_of_nonneg_right (hl z) dist_nonneg)

end Extends
end DistinctPressure.Pressure.Interval
