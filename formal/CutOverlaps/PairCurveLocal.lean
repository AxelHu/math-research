import CutOverlaps.PairCurveMetric
import CutOverlaps.PairCurveOrbit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! On the real slice a nonzero second derivative gives a
noncritical point for the radial logarithmic derivative. A
two-point estimate follows from strict differentiability. -/

noncomputable section
open Set Filter Topology RealMultipliers
namespace CutOverlaps.Curve.Model
open Components

variable {A : Type*} {Ω : Set ℂ} {f : A → ℂ → ℂ} (m : Model Ω f)

def traceLog (g : ℂ → ℂ) (t : ℝ) :=
  Real.log (deriv g (t:ℂ)).re / Real.log 2

theorem real_log (a : A) {z : ℂ} (hz : z ∈ m.locus) :
    traceLog (f a) z.re = reading (f a) z := by
  obtain ⟨x,hx,rfl⟩ := hz
  have eq := ofReal_re_of_im (m.real_deriv a _ hx)
  have norm : ‖deriv (f a) x‖ = |(deriv (f a) x).re| := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,eq]
  unfold traceLog reading Angles.radial
  rw [Complex.ofReal_re,norm,Real.log_abs]

theorem inverse_log (a : A) {z : ℂ} (hz : z ∈ m.locus)
    (nz : deriv (deriv (f a)) z ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), p.1 ∈ m.locus → p.2 ∈ m.locus →
      dist p.1 p.2 ≤ K * dist (reading (f a) p.1) (reading (f a) p.2) := by
  obtain ⟨t,ht,rfl⟩ := hz
  have inside := m.inside (mem_image_of_mem _ ht)
  have second := ofReal_re_of_im (m.real_second a _ ht)
  have first := ofReal_re_of_im (m.real_deriv a _ ht)
  have den : (deriv (f a) t).re ≠ 0 := fun e =>
    m.family.regular a _ inside (first.symm.trans (by simp [e]))
  have num : (deriv (deriv (f a)) t).re ≠ 0 := fun e => nz (second.symm.trans (by simp [e]))
  have der := (((m.family.letter a).hol.deriv _ inside).hasStrictDerivAt.real_of_complex.log
    den).div_const (Real.log 2)
  obtain ⟨C,localBound⟩ := Nonsingular.diagonal der
    (div_ne_zero (div_ne_zero num den) (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne')
  have cont : Continuous (fun p : ℂ × ℂ => (p.1.re,p.2.re)) := by fun_prop
  have tend : Tendsto (fun p : ℂ × ℂ => (p.1.re,p.2.re)) (𝓝 ((t:ℂ),(t:ℂ))) (𝓝 (t,t)) :=
    cont.tendsto _
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [tend.eventually localBound] with p bound
  intro hx hy
  have same : dist p.1 p.2 = dist p.1.re p.2.re := by
    rw [←Complex.isometry_ofReal.dist_eq,ofReal_re_of_im (m.real _ hx),ofReal_re_of_im (m.real _ hy)]
  rw [same,←m.real_log a hx,←m.real_log a hy]
  exact bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

end CutOverlaps.Curve.Model
