module

public import FourAnalysis.Weyl

@[expose] public section

/-!
# Energy of a set of large phase-space coefficients

A weighted average of Weyl translates and two scalar
Cauchy--Schwarz inequalities replace a fourth trace computation.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

open scoped Classical

variable {Y : Type*} [AddCommGroup Y] [Fintype Y]

/-- Number of representations of d as a difference from A. -/
def reps (A : Finset Y) (d : Y) : ℕ := (A.filter (fun v => d + v ∈ A)).card

/-- Unnormalised additive energy. -/
def energy (A : Finset Y) : ℝ := ∑ d, (reps A d : ℝ) ^ 2

lemma sum_difference (A : Finset Y) (g : Y → ℝ) :
    (∑ u ∈ A, ∑ v ∈ A, g (u-v)) = ∑ d, (reps A d : ℝ) * g d := by
  calc
    _ = ∑ v ∈ A, ∑ d, if d + v ∈ A then g d else 0 := by
      rw [sum_comm]
      refine sum_congr rfl (fun v _ => ?_)
      let f := fun u => if u ∈ A then g (u-v) else 0
      have he := Fintype.sum_equiv (Equiv.addRight v)
        (fun d => if d + v ∈ A then g d else 0) f (by
          intro d
          simp [f])
      rw [he]
      simp only [f, sum_ite_mem, univ_inter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun d _ => ?_)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl

/-- Cauchy--Schwarz grouped by the difference. -/
lemma energy_control (A : Finset Y) (g : Y → ℝ) :
    (∑ u ∈ A, ∑ v ∈ A, g (u-v)) ^ 2 ≤ energy A * ∑ d, (g d) ^ 2 := by
  rw [sum_difference]
  exact sum_mul_sq_le_sq_mul_sq univ (fun d => (reps A d : ℝ)) g

variable {X : Type*} [AddCommGroup X] [Fintype X]

def mass (A : Finset (Space X)) (f : X → ℂ) : ℝ :=
  ∑ u ∈ A, ‖amp u f f‖ ^ 2

def witness (A : Finset (Space X)) (f : X → ℂ) (x : X) : ℂ :=
  ∑ u ∈ A, conj (amp u f f) * weyl u f x

lemma witness_corr (A : Finset (Space X)) (f : X → ℂ) :
    (𝔼 x, conj (f x) * witness A f x) = (mass A f : ℂ) := by
  simp only [witness, mul_sum, expect_sum_comm, mass, Complex.ofReal_sum]
  refine sum_congr rfl (fun u _ => ?_)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  conv_rhs => lhs; unfold amp
  rw [expect_mul]
  refine expect_congr rfl (fun x _ => ?_)
  ring

lemma witness_norm (A : Finset (Space X)) (f : X → ℂ) :
    (𝔼 x, ‖witness A f x‖ ^ 2) =
      (∑ u ∈ A, ∑ v ∈ A, (conj (amp u f f) * amp v f f) * amp u f (weyl v f)).re := by
  have he : (𝔼 x, ‖witness A f x‖ ^ 2) =
      (𝔼 x, witness A f x * conj (witness A f x)).re := by
    simp only [mean_re, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [he]
  congr 1
  simp only [witness, map_sum, sum_mul_sum, expect_sum_comm, map_mul, Complex.conj_conj]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
  conv_rhs => rhs; unfold amp
  rw [mul_expect]
  refine expect_congr rfl (fun x _ => ?_)
  ring

lemma mass_sq (A : Finset (Space X)) {f : X → ℂ} (hf : Bounded f) :
    mass A f ^ 2 ≤ ∑ u ∈ A, ∑ v ∈ A, ‖amp (u-v) f f‖ := by
  have h := mul_mean_sq hf.conj (witness A f)
  rw [witness_corr, Complex.norm_of_nonneg (show 0 ≤ mass A f by
    unfold mass
    exact sum_nonneg (fun _ _ => sq_nonneg _)), witness_norm] at h
  refine h.trans ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  refine sum_le_sum (fun u _ => (norm_sum_le _ _).trans (sum_le_sum (fun v _ => ?_)))
  rw [norm_mul, norm_mul, Complex.norm_conj, gram_norm]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (amp_le_one u hf hf)).trans (amp_le_one v hf hf))

theorem mass_four (A : Finset (Space X)) {f : X → ℂ} (hf : Bounded f) :
    mass A f ^ 4 ≤ energy A * mass univ f := by
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (mass_sq A hf) 2).trans
    (energy_control A (fun u => ‖amp u f f‖))

end
end FourAnalysis.Inversion
