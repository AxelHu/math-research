import CutOverlaps.PlaceSelectComplexDiff

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

/-- The trace of two conjugated matrices is a Laurent polynomial
with three coefficients. -/
def wave (t c d e : ℂ) (n : ℕ) := c + d*t^n + e*t⁻¹^n

def noise (t c d e : ℂ) : List (ℂ × ℂ) :=
  [(1,(c^2 + 2*d*e) - conj (c^2 + 2*d*e)),
   (t⁻¹,2*c*e), (t^2,d^2), (t⁻¹^2,e^2),
   (conj t,-conj (2*c*d)), (conj (t⁻¹),-conj (2*c*e)),
   (conj (t^2),-conj (d^2)), (conj (t⁻¹^2),-conj (e^2))]

theorem expansion {t : ℂ} (nt : t ≠ 0) (c d e : ℂ) (n : ℕ) :
    wave t c d e n ^ 2 = (c^2 + 2*d*e) + (2*c*d)*t^n + (2*c*e)*t⁻¹^n +
      d^2*(t^2)^n + e^2*(t⁻¹^2)^n := by
  have h : t^n*t⁻¹^n = 1 := by rw [← mul_pow, mul_inv_cancel₀ nt,one_pow]
  rw [wave,← pow_mul,← pow_mul,Nat.mul_comm 2 n,pow_mul,pow_mul]
  linear_combination 2*d*e*h

theorem read_noise {t : ℂ} (nt : t ≠ 0) (c d e : ℂ) (n : ℕ) :
    wave t c d e n ^ 2 - conj (wave t c d e n ^ 2) =
      (2*c*d)*t^n + mix (noise t c d e) n := by
  rw [expansion nt]
  simp only [mix,noise,map_mul,map_add,map_pow,one_pow]
  ring

end Twist

end CutOverlaps.PlaceSelect
