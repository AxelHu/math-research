import EntropySecondOrder.Regular

/-!
# The posterior of a polynomial of the negative noise

Higher monomials reuse the time derivative on a generating label from
the Gaussian channel in paper 341.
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

theorem along_regular (k : ℕ) (i : Ω) : Regular (along S.w S.Z k i) := by
  let a := fun j => along S.w S.Z j i
  let R := fun t g => (k:ℝ) * (a k t g + g * a (k-1) t g) - a (k+2) t g -
                    g * a (k+1) t g + a k t g * (a 2 t g + g * a 1 t g)
  have h (j : ℕ) : Growth (a j) := S.along_growth j i
  refine ⟨h k,along_continuous S.w S.Z S.pos S.total k i,R,?_,?_,?_,
    fun t g => along_derivative S.w S.Z S.pos S.total k i t g⟩
  · have hu := Growth.coordinate
    exact (((((Growth.const k).mul ((h k).add (hu.mul (h (k-1))))).sub
      (h (k+2))).sub (hu.mul (h (k+1))))).add ((h k).mul ((h 2).add (hu.mul (h 1))))
  · intro t
    have hc (j : ℕ) : Continuous (a j t) :=
      along_continuous S.w S.Z S.pos S.total j i t
    unfold R
    fun_prop
  · intro g
    have hc (j : ℕ) : Continuous (fun t => a j t g) :=
      along_continuous_time S.w S.Z S.pos S.total j i g
    unfold R
    fun_prop

def posterior (p : ℝ[X]) (t x : ℝ) : ℝ :=
  (∑ i, S.w i * bell (x-exp t*S.Z i) * p.eval (exp t*S.Z i-x)) / mix S.w S.Z t x

def observed (p : ℝ[X]) (i : Ω) (t g : ℝ) :=
  S.posterior p t (g+exp t*S.Z i)

theorem posterior_mul (p : ℝ[X]) (t x : ℝ) :
    S.posterior p t x * mix S.w S.Z t x =
      ∑ i, S.w i * bell (x-exp t*S.Z i) * p.eval (exp t*S.Z i-x) :=
  div_mul_cancel₀ _ (mix_pos _ _ S.pos S.total _ _).ne'

theorem observed_add (p q : ℝ[X]) (i : Ω) (t g : ℝ) :
    S.observed (p+q) i t g = S.observed p i t g + S.observed q i t g := by
  simp only [observed,posterior,eval_add,mul_add,sum_add_distrib,add_div]

theorem observed_monomial (n : ℕ) (c : ℝ) (i : Ω) (t g : ℝ) :
    S.observed (monomial n c) i t g = c * along S.w S.Z n i t g := by
  rw [observed,posterior,along,posteriorPower,← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [eval_monomial]; ring

theorem observed_regular (p : ℝ[X]) (i : Ω) : Regular (S.observed p i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show S.observed (p+q) i = _ from funext fun t => funext (S.observed_add p q i t)]
    exact hp.add hq
  | monomial n c =>
    rw [show S.observed (monomial n c) i = _ from
      funext fun t => funext (S.observed_monomial n c i t)]
    exact (S.along_regular n i).scale c

theorem observed_zero (i : Ω) (t g : ℝ) : S.observed (poly 0) i t g = 1 := by
  simp only [poly_zero,observed,posterior,eval_one,mul_one]
  exact div_self (mix_pos S.w S.Z S.pos S.total _ _).ne'

theorem observed_one (i : Ω) (t g : ℝ) :
    S.observed (poly 1) i t g = sample S.w S.Z t i g := by
  simp only [poly_one,observed,posterior,eval_X,sample,score]

def modes (t : ℝ) (n : ℕ) (i : Ω) : H :=
  ((S.observed_regular (poly n) i).mem t).toLp _

theorem modes_ae (t : ℝ) (n : ℕ) (i : Ω) :
    ⇑(S.modes t n i) =ᵐ[std] S.observed (poly n) i t :=
  ((S.observed_regular (poly n) i).mem t).coeFn_toLp

theorem modes_zero (t : ℝ) : S.modes t 0 = fun _ => mode 0 := by
  funext i
  apply Lp.ext
  filter_upwards [S.modes_ae t 0 i,mode_ae 0] with g h₁ h₂
  rw [h₁,h₂,S.observed_zero,poly_zero,eval_one]

end Signal
end EntropySecondOrder
