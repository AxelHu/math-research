import EntropySecondOrder.Energy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A path in the cone of positive contractions

All estimates use the current value and derivative. The scalar function
`y` will be obtained by averaging noise splittings.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped Topology

structure Flow (P : Frame E) where
  A : ℝ → E →L[ℝ] E
  dA : ℝ → E →L[ℝ] E
  deriv : ∀ t, HasDerivAt A (dA t) t
  dcont : Continuous dA
  contra : ∀ t, Contraction (A t)
  riccati : ∀ t, P.Riccati (A t) (dA t)
  y : ℝ → ℝ
  dy : ∀ t, HasDerivAt y (2 * (y t - P.x (A t))) t
  avg : ∀ t, P.Average (A t) (y t)

namespace Flow

variable {P : Frame E} (U : Flow P)

def x (t : ℝ) := P.x (U.A t)
def dx (t : ℝ) := P.x (U.dA t)
def f (t : ℝ) := P.f (U.A t)
def Q (t : ℝ) := P.Q (U.A t)
def loss (t : ℝ) := P.loss (U.A t) (U.y t)
def rate (t : ℝ) := U.f t - U.loss t

/-- Tail assumptions needed after the interval comparison. -/
structure Ends (U : Flow P) : Prop where
  pos : ∀ t, 0 < U.x t
  start : Tendsto U.x atBot (𝓝 1)
  finish : Tendsto U.x atTop (𝓝 1)
  integrable : Integrable U.f

theorem cont : Continuous U.A :=
  continuous_iff_continuousAt.mpr fun t => (U.deriv t).continuousAt

theorem contY : Continuous U.y :=
  continuous_iff_continuousAt.mpr fun t => (U.dy t).continuousAt

theorem contX : Continuous U.x :=
  continuous_const.inner (U.cont.clm_apply continuous_const)

theorem contDX : Continuous U.dx :=
  continuous_const.inner (U.dcont.clm_apply continuous_const)

theorem contF : Continuous U.f := continuous_const.sub U.contX

theorem contQ : Continuous U.Q :=
  U.contX.sub ((U.cont.clm_apply continuous_const).inner (U.cont.clm_apply continuous_const))

theorem contLoss : Continuous U.loss :=
  ((continuous_const.mul U.contY).sub U.contX).min
    ((continuous_const.mul U.contF).div_const _)

theorem contRate : Continuous U.rate := U.contF.sub U.contLoss

theorem dx_eq (t : ℝ) : HasDerivAt U.x (U.dx t) t := by
  have h := (U.deriv t).clm_apply (hasDerivAt_const t P.e)
  simpa only [map_zero,add_zero,inner_zero_left,zero_add] using
    (hasDerivAt_const t P.e).inner ℝ h

theorem x_bounds (t : ℝ) : 0 ≤ U.x t ∧ U.x t ≤ 1 :=
  ⟨(U.contra t).nonneg P.e, ((U.contra t).upper P.e).trans_eq P.dot⟩

theorem f_nonneg (t : ℝ) : 0 ≤ U.f t := sub_nonneg.mpr (U.x_bounds t).2

theorem q_bounds (t : ℝ) : 0 ≤ U.Q t ∧ U.Q t ≤ U.x t * U.f t :=
  P.Q_bounds (U.contra t)

theorem q_le_f (t : ℝ) : U.Q t ≤ U.f t :=
  (U.q_bounds t).2.trans (mul_le_of_le_one_left (U.f_nonneg t) (U.x_bounds t).2)

theorem loss_bounds (t : ℝ) : 0 ≤ U.loss t ∧ U.loss t ≤ 2 * U.f t / 3 :=
  P.loss_bounds (U.contra t) (U.avg t)

theorem rate_nonneg (t : ℝ) : 0 ≤ U.rate t := by
  unfold rate
  linarith only [(U.loss_bounds t).2,U.f_nonneg t]

theorem dx_lower (t : ℝ) : U.x t * U.f t - 2 * U.Q t ≤ U.dx t / 2 :=
  P.riccati_first (U.riccati t)

theorem dx_neg (t : ℝ) : - U.dx t ≤ 2 * U.Q t := by
  linarith only [U.dx_lower t,(U.q_bounds t).2]

theorem intQ (h : U.Ends) : Integrable U.Q :=
  h.integrable.mono' U.contQ.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (U.q_bounds t).1]
    exact U.q_le_f t)

theorem intLoss (h : U.Ends) : Integrable U.loss :=
  h.integrable.mono' U.contLoss.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (U.loss_bounds t).1]
    linarith only [(U.loss_bounds t).2,U.f_nonneg t])

theorem intRate (h : U.Ends) : Integrable U.rate :=
  h.integrable.sub (U.intLoss h)

end Flow

end EntropySecondOrder
