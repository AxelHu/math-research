import EntropySecondOrder.Posterior
import EntropySecondOrder.Table
import EntropySecondOrder.Tensor
import EntropyIncrements.Heat.Projection

/-!
# Conditional moments give a continuously differentiable table

The projection identity holds for every shifted square-integrable test.
The cross entry is then a single conditional polynomial moment against
a fixed Gaussian polynomial.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

namespace Signal
variable {Ω : Type*} [Fintype Ω] (S : Signal Ω)
open Polynomial Moving

theorem test_identity (p : ℝ[X]) (t : ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ i, MemLp (fun g => φ (g+exp t*S.Z i)) 2 std) :
    (∑ i, S.w i * ∫ g, S.observed p i t g * φ (g+exp t*S.Z i) ∂std) =
      ∑ i, S.w i * ∫ g : ℝ, p.eval (-g) * φ (g+exp t*S.Z i) ∂std := by
  let u := fun i => exp t*S.Z i
  have h₁ := integral_observation S.w u
    (fun i g => S.observed p i t g * φ (g+exp t*S.Z i))
    (fun i => ((S.observed_regular p i).mem t).integrable_mul (hφ i))
  have h₂ := integral_observation S.w u
    (fun i g => p.eval (-g) * φ (g+exp t*S.Z i))
    (fun i => (polynomial_mem p).integrable_mul (hφ i))
  rw [h₁,h₂]
  apply integral_congr_ae
  filter_upwards with x
  simp only [u,observed,sub_add_cancel,neg_sub]
  congr 1
  calc
    _ = S.posterior p t x * mix S.w S.Z t x * φ x := by
      rw [mix,mul_sum,sum_mul]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [S.posterior_mul,sum_mul]
      exact sum_congr rfl (fun _ _ => by ring)

theorem modes_test (t : ℝ) (k : ℕ) {F : Ω → H} (φ : ℝ → ℝ)
    (he : ∀ i, ⇑(F i) =ᵐ[std] (fun g => φ (g + exp t*S.Z i))) :
    S.pair (S.modes t k) F = S.coeff F k := by
  have hφ (i : Ω) : MemLp (fun g => φ (g+exp t*S.Z i)) 2 std :=
    (Lp.memLp _).ae_eq (he i)
  rw [S.coeff_sum,Signal.pair]
  refine Eq.trans ?_ ((S.test_identity (poly k) t φ hφ).trans ?_)
  · apply sum_congr rfl
    intro i _
    rw [std_inner]
    apply congrArg (S.w i * ·)
    apply integral_congr_ae
    filter_upwards [he i,S.modes_ae t k i] with x hx hy
    rw [hx,hy]
  · apply sum_congr rfl
    intro i _
    rw [std_inner]
    apply congrArg (S.w i * ·)
    apply integral_congr_ae
    filter_upwards [he i,mode_ae k] with x hx hy
    rw [hx,hy]

def table (t : ℝ) : Table S where
  mark := S.modes t
  projected k j := S.modes_test t k (S.posterior (poly j) t) (S.modes_ae t j)
  constant := S.modes_zero t

theorem first_fisher (d : ℕ) (t : ℝ) :
    (frame d).x ((S.table t).K d) = fisher S.w S.Z t := by
  rw [Table.first,Signal.pair,fisher]
  apply sum_congr rfl
  intro i _
  rw [std_inner]
  apply congrArg (S.w i * ·)
  apply integral_congr_ae
  filter_upwards [S.modes_ae t 1 i] with x hx
  change S.modes t 1 i x * S.modes t 1 i x = _
  rw [hx,S.observed_one,sq]

theorem table_entry (k j : ℕ) (t : ℝ) :
    (S.table t).entry k j = ∑ i, S.w i *
      ∫ g : ℝ, (poly k).eval (-g) * S.observed (poly j) i t g ∂std := by
  rw [Table.entry,S.coeff_sum]
  exact sum_congr rfl (fun i _ => congrArg (S.w i * ·)
    (inner_toLp (polynomial_mem (poly k)) ((S.observed_regular (poly j) i).mem t)))

theorem table_regular (k j : ℕ) : ContDiff ℝ 1 (fun t => (S.table t).entry k j) := by
  simp_rw [S.table_entry]
  exact ContDiff.sum fun i _ => contDiff_const.mul
    ((S.observed_regular (poly j) i).tested (polynomial_mem (poly k)))

end Signal
end EntropySecondOrder
