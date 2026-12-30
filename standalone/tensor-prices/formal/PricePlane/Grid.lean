module

public import PricePlane.Detour

/-!
# Uniform finite grid for the boundary

The grid is fixed solely by the normalized radius and the required
accuracy. Both transport distances and one-dimensional projections
are controlled after rescaling.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Real

def projection (g x : Point) := g.1*x.1 + g.2*x.2

def radius (g : Point) := √(g.1^2 + g.2^2)

theorem projection_bound (g x y : Point) :
    |projection g x - projection g y| ≤ radius g * length x y := by
  unfold radius length projection
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [sq_nonneg (g.1*(y.2-x.2) - g.2*(y.1-x.1))]

theorem length_scale {R : ℝ} (hr : 0 ≤ R) (x y : Point) :
    length (R • x) (R • y) = R * length x y := by
  simp only [length,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_sub,mul_pow,
    ← mul_add,sqrt_mul (sq_nonneg R),sqrt_sq hr]

namespace Grid

variable (K ε : ℝ)

abbrev Axis := Fin (⌊2*K/(ε/2)⌋₊ + 1)
abbrev Cell := Axis K ε × Axis K ε

def index (x : ℝ) : Axis K ε :=
  ⟨min ⌊(x+K)/(ε/2)⌋₊ ⌊2*K/(ε/2)⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

def point (i : Axis K ε) : ℝ := (i.val : ℝ)*(ε/2) - K

def locate (x : Point) : Cell K ε := (index K ε x.1,index K ε x.2)

def center (i : Cell K ε) : Point := (point K ε i.1,point K ε i.2)

def Inside (x : Point) := |x.1| ≤ K ∧ |x.2| ≤ K

variable {K ε}

theorem axis_error (he : 0 < ε) {x : ℝ} (hx : |x| ≤ K) :
    (point K ε (index K ε x) - x)^2 ≤ (ε/2)^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h₁ := half_pos he
  have h₂ := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith : x+K ≤ 2*K) h₁.le)
  have h₃ := (le_div_iff₀ h₁).mp (Nat.floor_le
    (div_nonneg (by linarith : 0 ≤ x+K) h₁.le))
  have h₄ := (div_lt_iff₀ h₁).mp (Nat.lt_floor_add_one ((x+K)/(ε/2)))
  simp only [point,index,min_eq_left h₂]
  apply sq_le_sq.mpr
  rw [abs_of_pos h₁]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem close (he : 0 < ε) {x : Point} (hx : Inside K x) :
    length x (center K ε (locate K ε x)) ≤ ε := by
  apply (sqrt_le_left he.le).mpr
  exact (add_le_add (axis_error he hx.1) (axis_error he hx.2)).trans
    (by nlinarith [sq_nonneg ε])

theorem rescale {R : ℝ} (hr : 0 ≤ R) (he : 0 < ε) {x : Point} (hx : Inside K x) :
    length (R • x) (R • center K ε (locate K ε x)) ≤ ε*R := by
  rw [length_scale hr,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (close he hx) hr

end Grid
end PhasePrices.Plane
