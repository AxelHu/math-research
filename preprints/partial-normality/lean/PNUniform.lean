import PNEnergy
import PNAddition

/-! # The uniform cross-base second moment theorem -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

def Pair.freq (p : Pair) (i : ℕ) : ℝ := p.h * (p.c:ℝ)^i

theorem Pair.difference (p : Pair) {i j : ℕ} (h : j < i) :
    p.freq i - p.freq j = ↑(p.gap i j) := by
  rw [Pair.freq,Pair.freq,Pair.gap,Nat.cast_mul,
    Nat.cast_sub (Nat.pow_le_pow_right (Nat.zero_lt_of_lt p.hc) h.le)]
  push_cast
  ring

/-- The quadratic integral is small uniformly after fixing d digits and
adding an independent variable. No rate of convergence of an ergodic
average is an input. -/
theorem uniform_weyl (p : Pair) {a e : ℝ} (ha : 0 < a) (ha' : 2*a ≤ 1)
    (he : 0 < e) :
    ∃ B : ℕ, ∀ (N d : ℕ) (P : Digits p.b a) (τ μ : Measure ℝ),
      IsProbabilityMeasure τ → IsProbabilityMeasure μ →
      translated p.b d (P.tail 0) τ μ →
      ∀ u : ℕ → ℂ, (∀ i, ‖u i‖ ≤ 1) →
      (∫ x, ‖weyl p.freq u N x‖^2 ∂μ) ≤
        (N:ℝ)*(N*e + B + 2*(p.b:ℝ)*d) := by
  obtain ⟨B,hB⟩ := cf_bound p ha ha' he
  refine ⟨B,fun N d P τ μ hτ hμ htrans u hu => ?_⟩
  let A (i j : ℕ) := ‖fourier μ (p.freq i - p.freq j)‖
  refine (weyl_energy p.freq u N μ hu).trans
    (hB N d (P.toCF p.hb) A (fun _ _ => fourier_le _ _) ?_ ?_)
  · intro i j
    unfold A
    rw [← neg_sub (p.freq i) (p.freq j), fourier_neg, Complex.norm_conj]
  · intro i j hj
    unfold A
    rw [p.difference hj]
    exact htrans.bound _

end Normality
