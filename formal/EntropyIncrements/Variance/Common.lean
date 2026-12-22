import EntropyIncrements.Variance.Profile

/-!
# Synchronizing the limiting channels

The score, its mean at fixed Gaussian input, and its raw second
moment depend only on the law of the sum. The projected variance
depends on the decomposition. Only these latter terms need to be
charged separately.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

open MeasureTheory
namespace Criterion
universe u
variable {J : Type*} [Fintype J] {F : J → Factor.{u} ℝ}
  {j₀ : J} {w : J → ℝ} (h : Criterion F j₀ w)
include h

theorem common_test (j : J) (t g : ℝ) :
    (F j).test t g = (F j₀).test t g :=
  funext fun _ => (F j).law.same_score (F j₀).law (h.common j) t _

theorem envelope (t g : ℝ) (j : J) (a : (F j).Label) :
    (F j₀).test t g ((F j).Y a) ^ 2 ≤ (F j).law.cap (g^2) a := by
  rw [← h.common_test j]
  exact (F j).test_bound t g a

theorem common_total (j : J) (t : ℝ) :
    (F j).totalAt t = (F j₀).totalAt t := by
  funext g
  rw [Factor.totalAt,h.common_test j]
  exact h.same_second (h.envelope t g) j

theorem common_base (j : J) (t : ℝ) :
    (F j).baseAt t = (F j₀).baseAt t := by
  funext g
  rw [Factor.baseAt,h.common_test j,h.same_mean (h.envelope t g) j]
  rfl

theorem common_M (j : J) (t : ℝ) :
    ((F j).profile univ).M t = ((F j₀).profile univ).M t := by
  rw [Factor.full_integral,Factor.full_integral,h.common_total j]

theorem common_eta (j : J) (t : ℝ) : (F j).eta t = (F j₀).eta t := by
  rw [Factor.eta, Factor.eta,h.common_base j,h.common_M j]

theorem pointwise (t g : ℝ) :
    (∑ j, w j * (F j).gainAt t g) ≤ (F j₀).totalAt t g - (F j₀).baseAt t g := by
  have he (j : J) : (F j).gainAt t g = (F j).gain ((F j₀).test t g) := by
    rw [Factor.gainAt, h.common_test j]
  simp_rw [he]
  exact h.cap_bound (h.envelope t g)

theorem integrated (t : ℝ) :
    (∑ j, w j * (F j).Q t) ≤
      ((F j₀).profile univ).M t * (1-((F j₀).profile univ).M t) - (F j₀).eta t := by
  have hi (j : J) (_ : j ∈ univ) : Integrable (fun g => w j * (F j).gainAt t g) std :=
    ((F j).gain_integral t).1.const_mul (w j)
  have he := integral_mono (integrable_finset_sum univ hi)
    (((F j₀).raw_integral t).1.sub ((F j₀).square_integral t).1) (h.pointwise t)
  simp only [Pi.sub_apply] at he
  rw [integral_finset_sum univ hi,integral_sub ((F j₀).raw_integral t).1
    ((F j₀).square_integral t).1] at he
  simp only [integral_const_mul] at he
  refine he.trans_eq ?_
  rw [Factor.eta,Factor.full_integral]
  ring

/-- No analytic or truncation assumptions are required of the input. -/
def data (h : Criterion F j₀ w) :
    RealData w (F j₀).H (fun j => (F j).L) where
  full := (F j₀).profile univ
  part j := (F j).profile kept
  weight := h.weights
  projection t j := (h.common_M j t).symm.le.trans ((F j).no_increase t)
  η := (F j₀).eta
  Q j := (F j).Q
  eta_nonneg := (F j₀).eta_pos
  Q_nonneg j := (F j).Q_pos
  budget := h.integrated
  test t j q hq := by
    rw [← h.common_M j,← h.common_eta j]
    exact (F j).pair_test t q hq

theorem real_power : (∑ j, w j * shifted (F j).L) ≤ shifted (F j₀).H :=
  h.data.exact_power

end Criterion

end EntropyIncrements.Gauss.Factors
