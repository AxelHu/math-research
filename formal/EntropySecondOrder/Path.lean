import EntropySecondOrder.SmoothDeriv
import EntropySecondOrder.Parameter
import EntropySecondOrder.FirstScale

/-!
# From the initial path to a family of terminal estimates

The data at parameter zero are the contraction, Riccati inequality,
integrability and endpoint limits for its first coefficient. The only
separate spatial estimate needed is the average of the later scores.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped Topology

open Contraction

structure Path (P : Frame E) where
  K : ℝ → E →L[ℝ] E
  dK : ℝ → E →L[ℝ] E
  deriv : ∀ t, HasDerivAt K (dK t) t
  dcont : Continuous dK
  contra : ∀ t, Contraction (K t)
  riccati : ∀ t, P.Riccati (K t) (dK t)
  pos : ∀ t, 0 < P.x (K t)
  start : Tendsto (fun t => P.x (K t)) atBot (𝓝 1)
  finish : Tendsto (fun t => P.x (K t)) atTop (𝓝 1)
  integrable : Integrable (fun t => P.f (K t))

namespace Path

variable [FiniteDimensional ℝ E] {P : Frame E} (U : Path P)

def A (s t : ℝ) := curve (U.K t) s
def R (s t : ℝ) := Contraction.resolvent (U.K t) (exp (-2*s))
def dA (s t : ℝ) := exp (-2*s) • (U.R s t * U.dK t * U.R s t)
def x (s t : ℝ) := P.x (U.A s t)
def f (s t : ℝ) := P.f (U.A s t)
def Q (s t : ℝ) := P.Q (U.A s t)
def mass (s : ℝ) := ∫ t, U.f s t
def B (s : ℝ) := ∫ t, U.Q s t

def Averaging := ∀ s, 0 ≤ s → ∀ t, P.Average (U.A s t) (smooth (U.x s) t)

theorem derivA (s t : ℝ) : HasDerivAt (U.A s) (U.dA s t) t :=
  time_deriv (U.deriv t) (U.contra t) (exp_pos _)

theorem contR (s : ℝ) : Continuous (U.R s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let r := exp (-2*s)
  have hd : HasDerivAt (fun u => pencil (U.K u) r) (-((1-r) • U.dK t)) t := by
    simpa only [zero_sub] using HasDerivAt.sub (hasDerivAt_const t (1 : E →L[ℝ] E))
      ((U.deriv t).const_smul (1-r))
  exact (inverse_deriv hd ((U.contra t).isUnit (exp_pos _))).continuousAt

theorem contA (s : ℝ) : Continuous (U.A s) :=
  continuous_iff_continuousAt.mpr (fun t => (U.derivA s t).continuousAt)

theorem contX (s : ℝ) : Continuous (U.x s) :=
  continuous_const.inner ((U.contA s).clm_apply continuous_const)

theorem contF (s : ℝ) : Continuous (U.f s) := continuous_const.sub (U.contX s)

theorem contQ (s : ℝ) : Continuous (U.Q s) :=
  (U.contX s).sub (((U.contA s).clm_apply continuous_const).inner
    ((U.contA s).clm_apply continuous_const))

theorem smallX (s t : ℝ) : ‖U.x s t‖ ≤ 1 := by
  have h := (U.contra t).curve_contra s
  rw [Real.norm_of_nonneg (show 0 ≤ U.x s t from h.nonneg P.e)]
  exact (h.upper P.e).trans_eq P.dot

theorem intF (s : ℝ) : Integrable (U.f s) :=
  (U.integrable.const_mul (exp (2*max s 0))).mono' (U.contF s).aestronglyMeasurable
    (Eventually.of_forall (fun t => by
      rw [Real.norm_of_nonneg (show 0 ≤ U.f s t from (U.contra t).error_nonneg P s)]
      exact (U.contra t).error_bound P s))

theorem x_limit {l : Filter ℝ} (s : ℝ)
    (hl : Tendsto (fun t => P.x (U.K t)) l (𝓝 1)) :
    Tendsto (U.x s) l (𝓝 1) := by
  have hf : Tendsto (U.f s) l (𝓝 0) := by
    have hp : Tendsto (fun t => exp (2*max s 0) * P.f (U.K t)) l (𝓝 0) := by
      simpa only [sub_self,mul_zero] using (hl.const_sub 1).const_mul (exp (2*max s 0))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun t => (U.contra t).error_nonneg P s) (fun t => (U.contra t).error_bound P s)
  simpa only [f, Frame.f, sub_sub_cancel, sub_zero] using hf.const_sub 1

def family (h : U.Averaging) (s : ℝ) (hs : 0 ≤ s) : Flow P where
  A := U.A s
  dA := U.dA s
  deriv := U.derivA s
  dcont := continuous_const.smul (((U.contR s).mul U.dcont).mul (U.contR s))
  contra t := (U.contra t).curve_contra s
  riccati t := (U.contra t).adjust_riccati (exp_pos _) (U.riccati t)
  y := smooth (U.x s)
  dy := smooth_deriv (U.contX s) (U.smallX s)
  avg := h s hs

theorem family_ends (h : U.Averaging) (s : ℝ) (hs : 0 ≤ s) :
    (U.family h s hs).Ends where
  pos t := (U.contra t).adjust_pos (exp_pos _) (U.pos t)
  start := U.x_limit s U.start
  finish := U.x_limit s U.finish
  integrable := U.intF s

theorem two_scales (h : U.Averaging) (s : ℝ) (hs : 0 ≤ s) :
    max (1-exp (-U.mass s)) (1-63*exp (-2*U.mass s)) ≤ 2*U.B s :=
  (U.family h s hs).two_scales (U.family_ends h s hs)
    (fun t => smooth_complement (U.contX s) (U.smallX s) t)

end Path
end EntropySecondOrder
