import EntropyIncrements.Variance.UnboundedTests
import EntropyIncrements.Variance.FiniteBounds

/-!
# Pointwise limits at a common value of the Gaussian noise

Each factor chooses its own exhaustion. On finite rectangles the
formulas agree exactly with the Gaussian product-channel inputs.
At the limit only the law of the output enters the score.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

open MeasureTheory Correlated
namespace Factor
universe u
variable (F : Factor.{u} ℝ)

abbrev Yn (n : ℕ) := cutBlock F.X F.cuts n univ

def test (t g : ℝ) := F.law.scoreTest F.Y t g

def localTest (n : ℕ) (t g : ℝ) := F.law.finiteTest F.rectangles F.Y n t g

theorem localTest_eq (n : ℕ) (t g : ℝ) (a : F.row n) :
    F.localTest n t g (F.liftRow n a) = sample (F.wn n) (F.Yn n) t a g := by
  rw [localTest,Law.finite_expression,F.cut_eq,F.cut_eq]
  unfold sample score mix
  simp only [Function.comp_apply,numerator,density,mul_assoc]
  rfl

theorem test_limit (t g : ℝ) (a : F.Label) :
    Tendsto (fun n => F.localTest n t g a) atTop (𝓝 (F.test t g (F.Y a))) :=
  F.law.test_limit F.rectangles F.Y t g a

theorem test_bound (t g : ℝ) (a : F.Label) :
    F.test t g (F.Y a) ^ 2 ≤ F.law.cap (g^2) a :=
  F.law.test_cap F.rectangles F.Y t g a

theorem local_bound (t g : ℝ) (n : ℕ) (a : F.Label) (ha : a ∈ F.rectangles.cells n) :
    F.localTest n t g a ^ 2 ≤ F.law.cap (g^2) a :=
  F.law.finite_cap F.rectangles F.Y n t g a ha

def raw (n : ℕ) (t g : ℝ) := F.law.cut F.rectangles n (fun a => F.localTest n t g a ^ 2)
def square (n : ℕ) (t g : ℝ) := (F.law.cut F.rectangles n (F.localTest n t g)) ^ 2
def increment (n : ℕ) (t g : ℝ) :=
  F.law.finiteProjected F.swap F.rectangles n (F.localTest n t g)

def totalAt (t g : ℝ) := F.law.second (F.test t g ∘ F.Y)
def baseAt (t g : ℝ) := (F.law.mean (F.test t g ∘ F.Y)) ^ 2
def gainAt (t g : ℝ) := F.gain (F.test t g)

theorem raw_limit (t g : ℝ) : Tendsto (fun n => F.raw n t g) atTop (𝓝 (F.totalAt t g)) :=
  F.law.cut_second (F.test_limit t g) F.rectangles (sq_nonneg g) (F.local_bound t g)

theorem square_limit (t g : ℝ) :
    Tendsto (fun n => F.square n t g) atTop (𝓝 (F.baseAt t g)) :=
  (F.law.cut_first (F.test_limit t g) F.rectangles (sq_nonneg g) (F.local_bound t g)).pow 2

theorem increment_limit (t g : ℝ) :
    Tendsto (fun n => F.increment n t g) atTop (𝓝 (F.gainAt t g)) :=
  F.law.cut_projected F.swap (F.test_limit t g) F.rectangles (sq_nonneg g)
    (F.local_bound t g) F.admissible F.swap_mem

theorem raw_identity (n : ℕ) (t : ℝ) : F.raw n t =
    fun g => ∑ a, F.wn n a * (sample (F.wn n) (F.Yn n) t a g)^2 := by
  funext g
  rw [raw,F.cut_eq]
  simp only [F.localTest_eq]

theorem square_identity (n : ℕ) (t : ℝ) : F.square n t =
    fun g => avg (F.wn n) (sample (F.wn n) (F.Yn n) t) g ^ 2 := by
  funext g
  rw [square,F.cut_eq]
  simp only [F.localTest_eq,avg]

theorem increment_identity (n : ℕ) (t : ℝ) : F.increment n t =
    fun g => ∑ a, F.wn n a *
      (project (F.v n) kept (sample (F.wn n) (F.Yn n) t) a g -
        avg (F.wn n) (sample (F.wn n) (F.Yn n) t) g)^2 := by
  funext g
  rw [increment,F.cut_projected_eq]
  have he : F.localTest n t g ∘ F.liftRow n =
      (fun a => sample (F.wn n) (F.Yn n) t a g) := funext (F.localTest_eq n t g)
  simp only [he,F.localTest_eq,project,avg]

end Factor

end EntropyIncrements.Gauss.Factors
