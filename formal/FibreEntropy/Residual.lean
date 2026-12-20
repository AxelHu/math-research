import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
/-!
# The denominator lost on projecting away other factors

An integer evaluation is represented by its natural absolute value. Products
may vanish. No hypothesis of pairwise coprimality or distinct factors is used.
-/
namespace FibreEntropy

/-- The order of a point of order `d` after multiplication by `v`. -/
def residual (d v : ℕ) : ℕ := d / d.gcd v

theorem recombine (d v : ℕ) : residual d v * d.gcd v = d :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem residual_pos {d : ℕ} (hd : 0 < d) (v : ℕ) : 0 < residual d v := by
  exact Nat.div_pos (Nat.gcd_le_left v hd) (Nat.gcd_pos_of_pos_left v hd)

theorem residual_dvd_iff {d v t : ℕ} (hd : 0 < d) :
    residual d v ∣ t ↔ d ∣ v * t := by
  have hg := Nat.gcd_pos_of_pos_left v hd
  constructor
  · intro ht
    have hdt := (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left d v) hg).mp ht
    exact dvd_trans hdt (Nat.mul_dvd_mul (Nat.gcd_dvd_right d v) (dvd_refl t))
  · intro hdt
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left d v) hg).mpr
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d v)]
    exact hdt

/-- Removing a factor `x` can only increase the required part of a factor
which is still present. Here `v` is the product apart from both factors. -/
theorem residual_mono_remove {d x y v : ℕ} (hd : 0 < d)
    (h : d ∣ x * (y * v)) :
    residual d (x * v) ∣ residual (d.gcd (y * v)) v := by
  have hg := Nat.gcd_pos_of_pos_left (y * v) hd
  have hx : residual d (y * v) ∣ x :=
    (residual_dvd_iff hd).mpr (by rwa [Nat.mul_comm])
  have hv : d.gcd (y * v) ∣ v * residual (d.gcd (y * v)) v :=
    (residual_dvd_iff hg).mp (dvd_refl _)
  apply (residual_dvd_iff hd).mpr
  have hprod := Nat.mul_dvd_mul hx hv
  rw [recombine, ← Nat.mul_assoc] at hprod
  exact hprod

end FibreEntropy
