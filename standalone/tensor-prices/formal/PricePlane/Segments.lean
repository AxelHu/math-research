module

public import PricePlane.Bills
public import PricePlane.Detour

/-!
# Actual segment lengths used in the interpolation costs
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Real Fintype

def interpolate (a b : Point) (t : ℝ) : Point :=
  ((1-t)*a.1 + t*b.1,(1-t)*a.2 + t*b.2)

theorem left_part (a b : Point) {t : ℝ} (ht : 0 ≤ t) :
    Plane.length a (interpolate a b t) = t * Plane.length a b := by
  simp only [length,interpolate]
  rw [show ((1-t)*a.1+t*b.1-a.1)^2 + ((1-t)*a.2+t*b.2-a.2)^2 =
    t^2 * ((b.1-a.1)^2 + (b.2-a.2)^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq ht]

theorem right_part (a b : Point) {t : ℝ} (ht : t ≤ 1) :
    Plane.length (interpolate a b t) b = (1-t) * Plane.length a b := by
  simp only [length,interpolate]
  rw [show (b.1-((1-t)*a.1+t*b.1))^2 + (b.2-((1-t)*a.2+t*b.2))^2 =
    (1-t)^2 * ((b.1-a.1)^2 + (b.2-a.2)^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (sub_nonneg.mpr ht)]

theorem displacement (a v : Point) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    interpolate ((1-t)⁻¹ • a) (t⁻¹ • v) t = a + v := by
  have h1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  ext <;> simp [interpolate,← mul_assoc,mul_inv_cancel₀ h1,mul_inv_cancel₀ ht.1.ne']

namespace Geometry
variable {I : Type*} (G : Geometry I) (n : ℕ)

theorem travel_path (i : I) (k : ℕ) (route : Bool) (a b : Point)
    (hl : Plane.length a b = G.l i) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    G.travel n i k route t =
      Plane.length a (interpolate a b t) * G.width n i (if route then k else k+1) +
      Plane.length (interpolate a b t) b * G.width n i (if route then k+1 else k+2) := by
  rw [left_part a b ht.1,right_part a b ht.2,hl]
  cases route <;> rfl

theorem normalize_path (lam : ℝ) (i : I) :
    lam * (log √(card (G.Letter n i) : ℝ) + log √(card (G.Letter n i) : ℝ)) =
      G.normalize n lam i := by
  rw [log_sqrt (Nat.cast_nonneg _),add_halves,normalize]

end Geometry
end PhasePrices.Plane
