import CircleLists.TotalBessel

/-! A one-sided rescaling to control the total singular mass,
without dividing by the smallest singular value. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace CircleLists

variable {I X Y : Type*}

def scaleFamily (c : I → ℝ) (f : I → X → ℂ) (i : I) (x : X) : ℂ :=
  (c i : ℂ) * f i x

variable [Fintype X] [Fintype Y]

theorem scale_energy (w : X → ℝ) (c : I → ℝ) (f : I → X → ℂ) (i : I) :
    energy w (scaleFamily c f i) = c i ^ 2 * energy w (f i) := by
  simp only [energy, scaleFamily, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem scale_orthogonal {w : X → ℝ} {m : I → ℕ} {f : I → X → ℂ}
    (c : I → ℝ) (h : orthogonalOn w m f) : orthogonalOn w m (scaleFamily c f) := by
  intro i j he hij
  calc
    _ = ((c i : ℂ) * conj (c j : ℂ)) * ∑ x, (w x : ℂ) * (f i x * conj (f j x)) := by
      simp only [scaleFamily, map_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h i j he hij, mul_zero]

theorem scale_test (w : X → ℝ) (v : Y → ℝ) (P : I → X × Y → ℂ)
    (V : X × Y → ℂ) (f : I → X → ℂ) (g : I → Y → ℂ)
    (c : I → ℝ) (i : I) :
    ∑ z, product w v z * (test P (scaleFamily c f) g i z * V z).re =
    c i * ∑ z, product w v z * (test P f g i z * V z).re := by
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have ht : test P (scaleFamily c f) g i z * V z =
      (c i : ℂ) * (test P f g i z * V z) := by
    simp only [scaleFamily, test]
    ring
  rw [ht, Complex.re_ofReal_mul]
  ring

variable [Fintype I]

theorem normalized_coefficients {s : I → ℝ} {R : ℝ} (h : 0 < R)
    (hs : ∑ i, s i ^ 2 = R) :
    let a := Real.sqrt ((Fintype.card I : ℝ) / R)
    (∑ i, (a * s i)^2) = Fintype.card I ∧
    (a * R)^2 = Fintype.card I * R := by
  dsimp only
  have hi := div_nonneg (Nat.cast_nonneg (Fintype.card I) (α := ℝ)) h.le
  simp only [mul_pow, ← mul_sum, hs, Real.sq_sqrt hi]
  constructor <;> field_simp

end CircleLists
