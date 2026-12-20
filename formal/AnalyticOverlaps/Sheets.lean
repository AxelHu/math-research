import AnalyticOverlaps.Orbit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
At (x,y) with local degrees a,b, the normalized relation uᵃ = vᵇ
has gcd(a,b) branches of degrees b/gcd(a,b) and a/gcd(a,b).
-/

noncomputable section
namespace AnalyticOverlaps

open Finset
variable {X : Type*} (D : BranchData X) (n : ℕ)

def first (x y : X) : ℕ := D.mult n y / Nat.gcd (D.mult n x) (D.mult n y)
def second (x y : X) : ℕ := D.mult n x / Nat.gcd (D.mult n x) (D.mult n y)

def cost (b : X → X → ℕ) (x : X) : ℕ :=
  ∑ y ∈ D.fiber n (D.f^[n] x), b x y * (second D n x y - 1)

/-- Local branches, projection degrees and the Riemann-Hurwitz identity
for a collection of components closed under exchanging the coordinates. -/
structure Sheets (J : Type*) [Fintype J] where
  branches : J → X → X → ℕ
  degree₁ : J → ℕ
  degree₂ : J → ℕ
  genus : J → ℕ
  cap : ∀ x y, ∑ i, branches i x y ≤ Nat.gcd (D.mult n x) (D.mult n y)
  rows : ∀ i x, ∑ y ∈ D.fiber n (D.f^[n] x), branches i x y * first D n x y = degree₁ i
  balance : ∑ i, degree₁ i = ∑ i, degree₂ i
  hurwitz : ∀ i, (∑ x ∈ D.critical n, cost D n (branches i) x) + 2 =
    2 * degree₂ i + 2 * genus i

namespace Sheets

variable {D n} {J : Type*} [Fintype J] (Z : Sheets D n J)

def degree : ℕ := ∑ i, Z.degree₁ i
def charge (x : X) : ℕ := ∑ i, cost D n (Z.branches i) x

theorem row (x : X) :
    ∑ y ∈ D.fiber n (D.f^[n] x), (∑ i, Z.branches i x y) * first D n x y = Z.degree := by
  simp only [degree, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => Z.rows i x

theorem at_pair {x : X} (hx : 1 < D.mult n x) (y : X) :
    (∑ i, Z.branches i x y) * first D n x y ≤
      (∑ i, Z.branches i x y * (second D n x y - 1)) +
        (if 1 < D.mult n y then D.mult n y else 0) := by
  by_cases hy : 1 < D.mult n y
  · rw [if_pos hy]
    apply le_trans (Nat.mul_le_mul_right _ (Z.cap x y))
    unfold first
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact Nat.le_add_left _ _
  · have hy1 : D.mult n y = 1 := by
      have := D.mult_pos n y
      omega
    rw [if_neg hy, add_zero]
    simp only [first, second, hy1, Nat.gcd_one_right,
      Nat.div_one, mul_one]
    apply sum_le_sum
    exact fun _ _ => Nat.le_mul_of_pos_right _ (by omega)

/-- A ramified x paired with an unramified y costs at least one unit. -/
theorem charge_lower {x : X} (hx : x ∈ D.critical n) :
    Z.degree ≤ Z.charge x + D.weight n (D.f^[n] x) := by
  have h := sum_le_sum (s := D.fiber n (D.f^[n] x))
    (fun y _ => Z.at_pair (D.mem_critical.mp hx) y)
  rw [Z.row, sum_add_distrib] at h
  unfold charge cost
  rw [sum_comm]
  simpa only [BranchData.weight, BranchData.ramified, sum_filter] using h

theorem upper (h : ∀ i, Z.genus i ≤ 1) :
    ∑ x ∈ D.critical n, Z.charge x ≤ 2 * Z.degree := by
  unfold charge degree
  rw [sum_comm, Z.balance, mul_sum]
  exact sum_le_sum fun i _ => by
    have hri := Z.hurwitz i
    have hgi := h i
    omega

end Sheets
end AnalyticOverlaps
