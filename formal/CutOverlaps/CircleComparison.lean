import CutOverlaps.CircleAlternatives

/-! Two well separated levels cannot give the same pair
of comparable terms if all coefficient moduli vary by a
bounded factor. -/

noncomputable section
open Finset Polynomial
namespace CutOverlaps.Barrier

variable {i j : ℕ} {K N R a b u v : ℝ}

theorem collision (order : i < j) (kn : 0 ≤ K) (nn : 0 ≤ N)
    (big : 1 ≤ R) (gap : (K*N)^2 < R) (live : 0 < b)
    (small : a ≤ N*b) (large : v ≤ N*u)
    (left : u ≤ K*a*R^i) (right : b*R^j ≤ K*v) : False := by
  have pos := zero_lt_one.trans_le big
  have grow : R^i*R ≤ R^j := by
    rw [←pow_succ]
    exact pow_le_pow_right₀ big order
  apply (not_le_of_gt (mul_lt_mul_of_pos_left gap
    (show 0 < b * R^i from by positivity)))
  calc
    _ = b*(R^i*R) := mul_assoc _ _ _
    _ ≤ b*R^j := mul_le_mul_of_nonneg_left grow live.le
    _ ≤ K*v := right
    _ ≤ K*(N*u) := mul_le_mul_of_nonneg_left large kn
    _ ≤ K*(N*(K*a*R^i)) := by gcongr
    _ ≤ K*(N*(K*(N*b)*R^i)) := by gcongr
    _ = _ := by ring

variable {n : ℕ} {P : ℕ → ℂ[X]} {S : Set ℂ} {f : ℂ → ℂ}

structure Coefficients (P : ℕ → ℂ[X]) (n : ℕ) (S : Set ℂ) (K : ℝ) : Prop where
  live : ∀ z ∈ S, ∃ i ∈ range n, (P i).eval z ≠ 0
  ratio : ∀ z ∈ S, ∀ w ∈ S, ∀ i ∈ range n, ‖(P i).eval z‖ ≤ K * ‖(P i).eval w‖

def value (P : ℕ → ℂ[X]) (f : ℂ → ℂ) (z : ℂ) (i : ℕ) := (P i).eval z * f z ^ i

theorem Coefficients.compare (h : Coefficients P n S K) {z w : ℂ}
    (hz : z ∈ S) (hw : w ∈ S) (hi : i ∈ range n)
    (step : ‖f w‖ = ‖f z‖ * R) :
    ‖value P f w i‖ ≤ K * ‖value P f z i‖ * R^i ∧
    ‖value P f z i‖ * R^i ≤ K * ‖value P f w i‖ := by
  have pos : 0 ≤ ‖f w‖^i := by positivity
  rw [value,value,norm_mul,norm_mul,norm_pow,norm_pow]
  constructor
  · refine (mul_le_mul_of_nonneg_right (h.ratio w hw z hz i hi) pos).trans_eq ?_
    rw [step,mul_pow]
    ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (h.ratio z hz w hw i hi) pos).trans_eq
    (mul_assoc _ _ _))
  rw [step,mul_pow,mul_assoc]

end CutOverlaps.Barrier
