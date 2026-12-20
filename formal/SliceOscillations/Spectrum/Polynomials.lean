import SliceOscillations.Spectrum.SpectralIdentity

/-! Finite Fourier sums approximate the moving length in angular mean
square and, on each observed window-law sample, in empirical mean square. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Polynomials

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual Distribution Averages.Maximal

def poly (s : Finset ℤ) : C(Torus,ℂ) :=
  ∑ j ∈ s, fourierCoeff width j • fourier j

def err (s : Finset ℤ) :=
  ∫ x, ‖width x - poly s x‖ ^ 2 ∂Residual.haar

theorem point (s : Finset ℤ) (x : Torus) :
    poly s x = ∑ j ∈ s, fourierCoeff width j * fourier j x := by
  rw [poly,ContinuousMap.sum_apply]
  rfl

theorem small : Tendsto err atTop (𝓝 0) := by
  let m := Coefficients.square signal
  let f := m.toLp width
  let j := ContinuousMap.toLp (E := ℂ) 2 Residual.haar ℂ
  have h : Tendsto (fun s => j (poly s)) atTop (𝓝 f) := by
    simp only [poly,_root_.map_sum,map_smul]
    exact Coefficients.series m
  have eq (s : Finset ℤ) : err s = ‖f - j (poly s)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    have contin : j (poly s) =ᵐ[Residual.haar] (poly s : Torus → ℂ) :=
      ContinuousMap.coeFn_toLp Residual.haar (poly s)
    filter_upwards [Lp.coeFn_sub f (j (poly s)),m.coeFn_toLp,contin] with x u v z
    change (f - j (poly s)) x = f x - j (poly s) x at u
    change f x = width x at v
    change j (poly s) x = poly s x at z
    rw [u,v,z]
  simp_rw [funext eq]
  simpa only [sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] using
    ((tendsto_const_nhds (x := f)).sub h).norm.pow 2

def diff (a : ℕ → ℝ) (x : Torus) (s : Finset ℤ) (n : ℕ) :=
  ‖(a n : ℂ) - poly s (x+n • Rotation.shift)‖ ^ 2

theorem empirical {x : Torus} {a : ℕ → ℝ} (law : WindowLaw.Law (e x) a) (s : Finset ℤ) :
    Tendsto (avg (diff a x s)) atTop (𝓝 (err s)) := by
  let φ := fun z : Circle × (Fin 1 → ℝ) => ‖((z.2 0 : ℝ) : ℂ) - poly s (e.symm z.1)‖ ^ 2
  have c : Continuous φ :=
    ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_snd)).sub
      ((poly s).continuous.comp (e.symm.continuous.comp continuous_fst))).norm.pow 2
  have h := law 1 (fun _ => 0) φ c
  have eq : (fun n => φ (Windows.read (fun _ => 0) (WindowLaw.directions (e x)) a n))
      = diff a x s := by
    funext n
    change ‖(a (n+0) : ℂ) - poly s (e.symm (e x * spin n))‖ ^ 2 = _
    rw [← Rotation.step,e.symm_apply_apply]
    rfl
  have k : WindowLaw.joint (fun _ => 0) φ = err s := by
    rw [WindowLaw.joint,err,Arithmetic.mean]
    simp only [φ,spin,pow_zero,mul_one,e.symm_apply_apply]
    rfl
  rwa [eq,k] at h

end SliceOscillations.Spectrum.Polynomials
