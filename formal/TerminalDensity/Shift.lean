import TerminalDensity.Profile
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Interval tests for ordered densities and their translates.
All inequalities below use ordinary Lebesgue measure. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

theorem scale_ae {P : ℝ → Prop} (h : ∀ᵐ y : ℝ, P y) {a : ℝ} (ha : a ≠ 0) :
    ∀ᵐ x : ℝ, P (a * x) :=
  (volume.quasiMeasurePreserving_smul ha).ae h

theorem half_add_ae {P : ℝ → Prop} (h : ∀ᵐ y : ℝ, P y) (d : ℝ) :
    ∀ᵐ x : ℝ, P ((x + d) / 2) := by
  have hf : ∀ᵐ z : ℝ, P (z / 2) := by
    simpa only [div_eq_inv_mul] using scale_ae h (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
  exact (quasiMeasurePreserving_add_right volume d).ae hf

theorem not_ae_point (x : ℝ) : ∀ᵐ y : ℝ, y ≠ x := by
  simp [ae_iff, measure_singleton]

theorem Profile.pos {f : ℝ → ℝ} (hf : Profile f) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ prim f x :=
  intervalIntegral.integral_nonneg hx (fun u _ => hf.nn u)

/-- An order test on all strictly interior intervals recovers
the almost everywhere order without choosing point values. -/
theorem ae_of_differences {f g : ℝ → ℝ} (hf : Profile f) (hg : Profile g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x y : ℝ, a < x → x < y → y < b →
      prim f y - prim f x ≤ prim g y - prim g x) :
    ∀ᵐ u : ℝ, u ∈ Ioo a b → f u ≤ g u := by
  filter_upwards [hf.deriv hb, hg.deriv hb] with u hu hv
  intro hu'
  have uc : u ∈ Icc 0 b := ⟨ha.trans hu'.1.le, hu'.2.le⟩
  have hd := (hv uc).sub (hu uc)
  refine sub_nonneg.mp (right_slope hd (show u < (u+b)/2 by linarith [hu'.2]) ?_)
  intro x hx
  change 0 * (x - u) ≤ prim g x - prim f x - (prim g u - prim f u)
  linarith [h u x hu'.1 hx.1 (by linarith [hu'.2, hx.2])]

namespace Profile
variable {f : ℝ → ℝ}

theorem reflect (hf : Profile f) (u : ℝ) :
    Profile (fun t => f (2*u-t)) :=
  hf.comp (measurable_const.sub measurable_id)

theorem reflect_diff (hf : Profile f) (u l r : ℝ) :
    prim (fun t => f (2*u-t)) r - prim (fun t => f (2*u-t)) l =
      prim f (2*u-l) - prim f (2*u-r) := by
  rw [(hf.reflect u).diff, intervalIntegral.integral_comp_sub_left, hf.diff]

theorem affine (hf : Profile f) (t : ℝ) :
    Profile (fun u => f (2*u-t)) :=
  hf.comp ((measurable_const.mul measurable_id).sub measurable_const)

theorem affine_diff (hf : Profile f) (t l r : ℝ) :
    prim (fun u => f (2*u-t)) r - prim (fun u => f (2*u-t)) l =
      (2 : ℝ)⁻¹ * (prim f (2*r-t) - prim f (2*l-t)) := by
  rw [(hf.affine t).diff, intervalIntegral.integral_comp_mul_sub _ (by norm_num),
    smul_eq_mul, hf.diff]

theorem affine_cont (hf : Profile f) (l r : ℝ) :
    Continuous (fun t => prim (fun u => f (2*u-t)) r - prim (fun u => f (2*u-t)) l) := by
  simp only [hf.affine_diff]
  exact continuous_const.mul ((hf.cont.comp (continuous_const.sub continuous_id)).sub
    (hf.cont.comp (continuous_const.sub continuous_id)))

theorem rise (hf : Profile f) : Monotone (prim f) := by
  intro x y hxy
  rw [← sub_nonneg, hf.diff]
  exact intervalIntegral.integral_nonneg hxy (fun u _ => hf.nn u)

end Profile
end TerminalDensity
