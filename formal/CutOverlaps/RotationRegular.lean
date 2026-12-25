import CutOverlaps.RotationCovariance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The strongly continuous right regular action on a compact group. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Regular
open Orbit Rotor CompactTurn
open InnerProductSpace

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul Γ]
    (μ : Measure Γ) [μ.IsMulRightInvariant]

def shift (g : Γ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_mul_right μ g)

theorem shift_one (f : Lp ℝ 2 μ) : shift μ 1 f = f := by
  change Lp.compMeasurePreserving _ (measurePreserving_mul_right μ 1) f = f
  simpa only [mul_one] using Lp.compMeasurePreserving_id_apply f

theorem shift_mul (g h : Γ) (f : Lp ℝ 2 μ) :
    shift μ (g*h) f = shift μ g (shift μ h f) := by
  have eq := Lp.compMeasurePreserving_comp_apply f
    (measurePreserving_mul_right μ h) (measurePreserving_mul_right μ g)
  simp only [Function.comp_def,mul_assoc] at eq
  exact eq

def action (g : Γ) : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective (shift μ g) (by
    intro f
    exact ⟨shift μ g⁻¹ f,by rw [←shift_mul,mul_inv_cancel,shift_one]⟩)

def rep : Γ →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) where
  toFun := action μ
  map_one' := DFunLike.ext _ _ (shift_one μ)
  map_mul' g h := DFunLike.ext _ _ (shift_mul μ g h)

section Topology

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]

theorem strong (f : Lp ℝ 2 ν) : Continuous (fun g => rep ν g f) := by
  let right : C(G × G,G) := ⟨fun p => p.2 * p.1,continuous_snd.mul continuous_fst⟩
  have hf : Continuous (fun _ : G => f) := continuous_const
  exact hf.compMeasurePreservingLp right.curry.continuous
    (fun g => measurePreserving_mul_right ν g) (by norm_num)

end Topology

end Regular
end CutOverlaps.Dictionary.MetricCode
end

/-! An orthogonal translate gives the factor one half in the second
moment of a coefficient. Connectedness supplies the translate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Regular
open Orbit Rotor CompactTurn
open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bessel_two {x z : E} (eq : ‖z‖ = ‖x‖) (orth : ⟪x,z⟫ = 0) (y : E) :
    ⟪x,y⟫^2 + ⟪z,y⟫^2 ≤ ‖x‖^2 * ‖y‖^2 := by
  by_cases hx : x = 0
  · have hz : z = 0 := norm_eq_zero.mp (by rw [eq,hx,norm_zero])
    simp [hx,hz]
  have px := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hz : ⟪z,x⟫ = 0 := (real_inner_comm _ _).trans orth
  let w := (‖x‖^2) • y - (⟪x,y⟫ • x + ⟪z,y⟫ • z)
  have p : 0 ≤ ⟪w,w⟫ := real_inner_self_nonneg
  unfold w at p
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,real_inner_smul_left,
    inner_smul_right,real_inner_self_eq_norm_sq,orth,hz,real_inner_comm x y,real_inner_comm z y,eq] at p
  apply (mul_le_mul_iff_right₀ px).mp
  linarith only [p]

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableMul Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ]

omit [MeasurableMul Γ] in
theorem find_zero [PreconnectedSpace Γ] {F : Γ → ℝ} (co : Continuous F)
    (high : 0 ≤ F 1) (zero : (∫ x, F x ∂μ) = 0) : ∃ x, F x = 0 := by
  obtain ⟨a,_,minimal⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty co.continuousOn
  have lo : F a ≤ 0 := by
    have h := integral_mono (μ := μ) (integrable_const (F a))
      (co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x => minimal (mem_univ x))
    simpa only [integral_const,probReal_univ,one_smul,zero] using h
  exact intermediate_value_univ a 1 co ⟨lo,high⟩

variable [μ.IsMulLeftInvariant] [PreconnectedSpace Γ] (ρ : Γ →* (E ≃ₗᵢ[ℝ] E))
    (co : ∀ x, Continuous (fun g => ρ g x))

include co in
theorem half_bound (x y : E) (zero : (∫ g, ⟪x,ρ g x⟫ ∂μ) = 0) :
    (∫ g, ⟪x,ρ g y⟫^2 ∂μ) ≤ ‖x‖^2 * ‖y‖^2 / 2 := by
  obtain ⟨h,orth⟩ := find_zero μ (continuous_const.inner (co x))
    (show 0 ≤ ⟪x,ρ 1 x⟫ by rw [map_one];exact real_inner_self_nonneg) zero
  let F := fun g => ⟪x,ρ g y⟫^2
  let G := fun g => ⟪ρ h x,ρ g y⟫^2
  have eq : (∫ g, G g ∂μ) = ∫ g, F g ∂μ := by
    rw [←integral_mul_left_eq_self G h]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    change ⟪ρ h x,ρ (h*g) y⟫ ^ 2 = ⟪x,ρ g y⟫ ^ 2
    rw [map_mul]
    change ⟪ρ h x,ρ h (ρ g y)⟫ ^ 2 = _
    rw [(ρ h).inner_map_map]
  have ia : Integrable F μ := ((continuous_const.inner (co y)).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ib : Integrable G μ := ((continuous_const.inner (co y)).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have bound : (∫ g, F g + G g ∂μ) ≤ ∫ _ : Γ, ‖x‖^2 * ‖y‖^2 ∂μ := by
    refine integral_mono (ia.add ib) (integrable_const _) fun g => ?_
    simpa only [(ρ g).norm_map] using bessel_two ((ρ h).norm_map x) orth (ρ g y)
  rw [integral_add ia ib,eq,integral_const,probReal_univ,one_smul] at bound
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_two]; exact bound)


end Regular
end CutOverlaps.Dictionary.MetricCode
end

/-! Continuous test functions regarded as vectors in the right regular
representation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Regular
open Orbit Rotor CompactTurn
open InnerProductSpace
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ]
    {f g : Γ → ℝ} {C : ℝ}

def vec (cf : Continuous f) : Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ ⟨f,cf⟩

omit [Group Γ] [IsTopologicalGroup Γ] in
theorem vec_ae (cf : Continuous f) : vec μ cf =ᵐ[μ] f :=
  ContinuousMap.coeFn_toLp μ (p := 2) (𝕜 := ℝ) ⟨f,cf⟩

omit [Group Γ] [IsTopologicalGroup Γ] in
theorem inner_vec (cf : Continuous f) (cg : Continuous g) :
    ⟪vec μ cf,vec μ cg⟫ = ∫ z, f z * g z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vec_ae μ cf,vec_ae μ cg] with z hz ht
  simp only [hz,ht]
  exact mul_comm (g z) (f z)

omit [Group Γ] [IsTopologicalGroup Γ] in
theorem vec_bound (cf : Continuous f) (pos : 0 < C) (bound : ∀ z, |f z| ≤ C) :
    ‖vec μ cf‖ ≤ C := by
  have h : ‖vec μ cf‖^2 ≤ C^2 := by
    rw [←real_inner_self_eq_norm_sq,inner_vec]
    have ia := (cf.mul cf).integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)
    refine (integral_mono ia (integrable_const (C^2)) ?_).trans_eq (by simp)
    intro z
    simpa only [sq_abs,←sq] using pow_le_pow_left₀ (abs_nonneg _) (bound z) 2
  exact le_of_sq_le_sq h pos.le

def coeff (f g : Γ → ℝ) (x : Γ) := ∫ z, f z * g (z*x) ∂μ

variable [μ.IsMulRightInvariant]

theorem rep_vec (cf : Continuous f) (t : Γ) :
    rep μ t (vec μ cf) = vec μ (cf.comp (continuous_id.mul (continuous_const (y := t)))) := by
  apply Lp.ext
  have a := Lp.coeFn_compMeasurePreserving (vec μ cf) (measurePreserving_mul_right μ t)
  have b := (measurePreserving_mul_right μ t).quasiMeasurePreserving.ae_eq_comp (vec_ae μ cf)
  exact (a.trans b).trans (vec_ae μ _).symm

theorem coeff_vec (cf : Continuous f) (cg : Continuous g) (t x : Γ) :
    ⟪rep μ t (vec μ cf),rep μ x (vec μ cg)⟫ = coeff μ f g (t⁻¹*x) := by
  rw [rep_vec,rep_vec,inner_vec,coeff,←integral_mul_right_eq_self
    (fun z => f z * g (z * (t⁻¹*x))) t]
  simp only [Function.comp_apply,Pi.mul_apply,id_eq,←mul_assoc,mul_inv_cancel_right]

theorem coeff_simple (cf : Continuous f) (cg : Continuous g) (x : Γ) :
    ⟪vec μ cf,rep μ x (vec μ cg)⟫ = coeff μ f g x := by
  rw [rep_vec,inner_vec]
  rfl


end Regular
end CutOverlaps.Dictionary.MetricCode
end

/-! Continuous coefficients and their uniform mean-square modulus. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Regular
open Orbit Rotor CompactTurn
open InnerProductSpace
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant]
    {f g : Γ → ℝ} {c r η : ℝ}

omit [μ.IsMulLeftInvariant] in
theorem continuous_coeff (cf : Continuous f) (cg : Continuous g) :
    Continuous (coeff μ f g) := by
  have eq : coeff μ f g = fun x => ⟪vec μ cf,rep μ x (vec μ cg)⟫ :=
    funext fun x => (coeff_simple μ cf cg x).symm
  rw [eq]
  exact continuous_const.inner (strong μ _)

omit [μ.IsMulRightInvariant] in
theorem coeff_mean (cf : Continuous f) (cg : Continuous g) :
    (∫ x, coeff μ f g x ∂μ) = (∫ z, f z ∂μ) * ∫ z, g z ∂μ := by
  have ia : Integrable (Function.uncurry fun x z => f z * g (z*x)) (μ.prod μ) :=
    ((cf.comp continuous_snd).mul (cg.comp (continuous_snd.mul continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold coeff
  rw [integral_integral_swap ia]
  simp only [integral_const_mul,integral_mul_left_eq_self,integral_mul_const]

theorem modulus (all : ∀ m, ∃ L, 0 < L ∧ Covar.Speeds Γ m L)
    (pc : 0 < c) (pe : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : Γ, dist t 1 ≤ r →
      ∀ f g : Γ → ℝ, Continuous f → Continuous g →
       (∀ z, |f z| ≤ c) → (∀ z, |g z| ≤ c) →
       (∫ x, (coeff μ f g (t⁻¹*x) - coeff μ f g x)^2 ∂μ) ≤ η := by
  obtain ⟨r,pr,ok⟩ := Covar.modulus_of_speeds (E := Lp ℝ 2 μ) μ all pc pe
  refine ⟨r,pr,fun t ht f g cf cg hf hg => ?_⟩
  have b := ok t ht (rep μ) (strong μ) _ _ (vec_bound μ cf pc hf) (vec_bound μ cg pc hg)
  simpa only [coeff_vec μ cf cg,coeff_simple μ cf cg] using b


end Regular
end CutOverlaps.Dictionary.MetricCode
end

/-! Continuous probability densities and centered moments. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Regular
open Orbit Rotor CompactTurn
open InnerProductSpace
variable {Γ : Type*} [MetricSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] {f g : Γ → ℝ} {c r η : ℝ}

def fluct (f : Γ → ℝ) (x : Γ) := f x - 1

def variance (μ : Measure Γ) (f : Γ → ℝ) := ∫ x, (fluct f x)^2 ∂μ

structure Density (μ : Measure Γ) (f : Γ → ℝ) : Prop where
  cont : Continuous f
  nn : ∀ x, 0 ≤ f x
  mean : ∫ x, f x ∂μ = 1

theorem integ (μ : Measure Γ) [IsProbabilityMeasure μ] (cf : Continuous f) :
    Integrable f μ := cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [MetricSpace Γ] [CompactSpace Γ] [BorelSpace Γ] in
theorem variance_nonneg (μ : Measure Γ) (f : Γ → ℝ) :
    0 ≤ variance μ f := integral_nonneg fun _ => sq_nonneg _

omit [CompactSpace Γ] [BorelSpace Γ] [MeasurableSpace Γ] in
theorem continuous_fluct (cf : Continuous f) : Continuous (fluct f) :=
  cf.sub continuous_const

theorem norm_sq (μ : Measure Γ) [IsProbabilityMeasure μ] (cf : Continuous f) :
    ‖vec μ cf‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,inner_vec]
  simp only [sq]

theorem cauchy (μ : Measure Γ) [IsProbabilityMeasure μ]
    (cf : Continuous f) (cg : Continuous g) :
    (∫ z, f z * g z ∂μ)^2 ≤ (∫ z, f z ^ 2 ∂μ) * ∫ z, g z ^ 2 ∂μ := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℝ) (vec μ cf) (vec μ cg)) 2
  rwa [Real.norm_eq_abs,sq_abs,inner_vec,mul_pow,norm_sq,norm_sq] at h

namespace Density

variable (hf : Density μ f) (hg : Density μ g)

include hf

theorem centered : (∫ x, fluct f x ∂μ) = 0 := by
  unfold fluct
  rw [integral_sub (integ μ hf.cont) (integrable_const _),hf.mean]
  simp

theorem cross (hg : Density μ g) : (∫ x, fluct f x * fluct g x ∂μ) =
    (∫ x, f x * g x ∂μ) - 1 := by
  have h (x) : fluct f x * fluct g x = (f x * g x - f x) - fluct g x := by
    unfold fluct
    ring
  simp only [h]
  change (∫ x, (f*g) x - f x - fluct g x ∂μ) = _
  rw [integral_sub (integ μ ((hf.cont.mul hg.cont).sub hf.cont))
    (integ μ (continuous_fluct hg.cont)),hg.centered,sub_zero,
    integral_sub (integ μ (hf.cont.mul hg.cont)) (integ μ hf.cont),hf.mean]
  rfl

theorem var_eq : variance μ f = (∫ x, f x * f x ∂μ) - 1 := by
  simp only [variance,sq,hf.cross hf]

theorem var_upper (bound : ∀ x, f x ≤ c) : variance μ f ≤ c-1 := by
  rw [hf.var_eq]
  have h := integral_mono (integ μ (hf.cont.mul hf.cont))
    (integ μ (continuous_const.mul hf.cont)) (fun x =>
      mul_le_mul_of_nonneg_right (bound x) (hf.nn x))
  simp only [Pi.mul_apply,integral_const_mul,hf.mean,mul_one] at h
  exact sub_le_sub h le_rfl

theorem covariance (hg : Density μ g) :
    ((∫ x, f x * g x ∂μ) - 1)^2 ≤ variance μ f * variance μ g := by
  rw [←hf.cross hg]
  exact cauchy μ (continuous_fluct hf.cont) (continuous_fluct hg.cont)

end Density

end Regular
end CutOverlaps.Dictionary.MetricCode
end

/-! The centered coefficient has at most half the product variance.
Consequently every density bounded by 5/2 contracts centered tests by
a fixed factor, independent of the compact connected group. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Regular
open Orbit Rotor CompactTurn
open InnerProductSpace
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant]
    {f g : Γ → ℝ} {c r η : ℝ}

namespace Density

variable (hf : Density μ f) (hg : Density μ g)
include hf hg

theorem coefficient : Density μ (coeff μ f g) := by
  refine ⟨continuous_coeff μ hf.cont hg.cont,fun x =>
    integral_nonneg fun z => mul_nonneg (hf.nn z) (hg.nn _),?_⟩
  rw [coeff_mean μ hf.cont hg.cont,hf.mean,hg.mean,mul_one]

omit [μ.IsMulLeftInvariant] in
theorem centered_coeff (x : Γ) :
    coeff μ (fluct f) (fluct g) x = fluct (coeff μ f g) x := by
  have shift : Density μ (fun z => g (z*x)) :=
    ⟨hg.cont.comp (continuous_id.mul continuous_const),fun _ => hg.nn _,
      (integral_mul_right_eq_self g x).trans hg.mean⟩
  exact hf.cross shift

variable [PreconnectedSpace Γ]

theorem variance_coeff :
    variance μ (coeff μ f g) ≤ variance μ f * variance μ g / 2 := by
  have cf := continuous_fluct hf.cont
  have cg := continuous_fluct hg.cont
  have zero : (∫ x, ⟪vec μ cf,rep μ x (vec μ cf)⟫ ∂μ) = 0 := by
    simp only [coeff_simple μ cf cf,coeff_mean μ cf cf,hf.centered,zero_mul]
  have le := half_bound μ (rep μ) (strong μ) _ (vec μ cg) zero
  simp only [coeff_simple μ cf cg,hf.centered_coeff hg,norm_sq] at le
  exact le

theorem contract {h : Γ → ℝ} (hh : Density μ h) (bound : ∀ x, h x ≤ 5/2) :
    (∫ x, h x * coeff μ f g x ∂μ) - 1 ≤ variance μ f / 2 + 3/8 * variance μ g := by
  have lo := hh.covariance (hf.coefficient hg)
  have le := mul_le_mul (hh.var_upper bound) (hf.variance_coeff hg)
    (variance_nonneg _ _) (by norm_num : (0:ℝ) ≤ 5/2 - 1)
  have pos : 0 ≤ variance μ f / 2 + 3/8 * variance μ g := by
    have := variance_nonneg μ f
    have := variance_nonneg μ g
    positivity
  apply le_of_sq_le_sq _ pos
  exact (lo.trans le).trans (by linarith only [sq_nonneg (variance μ f / 2 - 3/8 * variance μ g)])

end Density

end Regular
end CutOverlaps.Dictionary.MetricCode
end
