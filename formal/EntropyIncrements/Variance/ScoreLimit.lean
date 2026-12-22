import EntropyIncrements.Variance.ScoreCap
import EntropyIncrements.Variance.Traces
import EntropyIncrements.Countable.Product

/-!
# A common score for different finite approximations

The two kernel functions defining a Gaussian score are bounded on
the entire line. Equality in distribution is thus enough to identify
the limit, regardless of the truncations chosen for individual factors.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

def Bounded {G : Type*} (f : G → ℝ) : Prop := ∃ M, ∀ x, |f x| ≤ M

def numerator (t x y : ℝ) := bell (x-exp t*y) * (exp t*y-x)
def density (t x y : ℝ) := bell (x-exp t*y)

theorem numerator_bounded (t x : ℝ) : Bounded (numerator t x) := by
  refine ⟨2,fun y => ?_⟩
  let z := x-exp t*y
  have h := bell_sq_diff_le z 0
  rw [show bell 0 = 1 by simp [bell],zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  rw [numerator,abs_mul,abs_of_pos (bell_pos _),abs_sub_comm]
  change bell z * |z| ≤ 2
  have ha : 2*|z| ≤ z^2 + 1 := by nlinarith [sq_abs z,sq_nonneg (|z|-1)]
  nlinarith only [mul_le_mul_of_nonneg_right ha (bell_pos z).le,h,bell_le_one z]

theorem density_bounded (t x : ℝ) : Bounded (density t x) := by
  refine ⟨1,fun y => ?_⟩
  rw [density,abs_of_pos (bell_pos _)]
  exact bell_le_one _

namespace Law

variable {α β G : Type*} (P : Law α) (Q : Law β)

/-- Equality of pushforwards, tested on bounded functions. -/
def Same (Y : α → G) (Z : β → G) : Prop :=
  ∀ f : G → ℝ, Bounded f → P.mean (f ∘ Y) = Q.mean (f ∘ Z)

def scoreAt (Y : α → ℝ) (t x : ℝ) :=
  P.mean (numerator t x ∘ Y) / P.mean (density t x ∘ Y)

theorem same_score {Y : α → ℝ} {Z : β → ℝ} (h : P.Same Q Y Z) (t x : ℝ) :
    P.scoreAt Y t x = Q.scoreAt Z t x := by
  rw [scoreAt,scoreAt,h _ (numerator_bounded t x),h _ (density_bounded t x)]

variable (S : Exhaustion α) (Y : α → ℝ)

def scoreTest (t g y : ℝ) := P.scoreAt Y t (g+exp t*y)

def finiteTest (n : ℕ) (t g : ℝ) (a : α) :=
  score (cutWeight P.p (S.cells n)) (fun i => Y i.1) t (g+exp t*Y a)

theorem kernel_sum {f : ℝ → ℝ} (hf : Bounded f) :
    Summable (fun a => P.p a * f (Y a)) := by
  obtain ⟨M,hM⟩ := hf
  exact P.bounded_mean (f := f ∘ Y) (fun i => hM (Y i))

theorem den_pos (t x : ℝ) (a : α) : 0 < P.mean (density t x ∘ Y) :=
  lt_of_lt_of_le (mul_pos (P.pos a) (bell_pos _))
    ((P.kernel_sum Y (density_bounded t x)).le_tsum a
      (fun i _ => (mul_pos (P.pos i) (bell_pos _)).le))

theorem sum_on_cut (n : ℕ) (f : ℝ → ℝ) :
    (∑ i : ↥(S.cells n), cutWeight P.p (S.cells n) i * f (Y i.1)) =
      P.cut S n (f ∘ Y) := by
  rw [cut, ← sum_coe_sort (S.cells n),sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [cutWeight,mass,div_mul_eq_mul_div,Function.comp_apply]

theorem finite_expression (n : ℕ) (t g : ℝ) (a : α) :
    P.finiteTest S Y n t g a =
      P.cut S n (numerator t (g+exp t*Y a) ∘ Y) /
        P.cut S n (density t (g+exp t*Y a) ∘ Y) := by
  rw [← sum_on_cut,← sum_on_cut,finiteTest,score,mix]
  simp only [numerator,density,mul_assoc]

theorem test_limit (t g : ℝ) (a : α) :
    Tendsto (fun n => P.finiteTest S Y n t g a)
      atTop (𝓝 (P.scoreTest Y t g (Y a))) := by
  simp_rw [finite_expression]
  let x := g+exp t*Y a
  exact (P.limit_cut_fixed S (P.kernel_sum Y (numerator_bounded t x))).div
    (P.limit_cut_fixed S (P.kernel_sum Y (density_bounded t x))) (P.den_pos Y t x a).ne'

theorem finite_cap (n : ℕ) (t g : ℝ) (a : α) (ha : a ∈ S.cells n) :
    P.finiteTest S Y n t g a ^ 2 ≤ P.cap (g^2) a := by
  let i : ↥(S.cells n) := ⟨a,ha⟩
  have hh := sample_log _ (fun j => Y j.1) (cutWeight_pos P.pos (S.cells n))
    (cutWeight_sum P.pos (S.present n)) t i g
  have he : P.p a ≤ cutWeight P.p (S.cells n) i :=
    (le_div_iff₀ (P.mass_pos S n)).mpr (mul_le_of_le_one_right (P.pos a).le (P.mass_le S n))
  exact hh.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (log_le_log (P.pos a) he) (by norm_num)))

include S in
theorem test_cap (t g : ℝ) (a : α) :
    P.scoreTest Y t g (Y a) ^ 2 ≤ P.cap (g^2) a :=
  le_of_tendsto ((P.test_limit S Y t g a).pow 2)
    ((S.eventually_mem a).mono fun n h => P.finite_cap S Y n t g a h)

end Law

end EntropyIncrements.Gauss.Factors
