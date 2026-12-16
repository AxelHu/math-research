import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-! Finite order ledgers. The splitting degrees, local inputs and
divisor degrees are hypotheses. All orders are integers; l denotes
twice the charge λ. -/

namespace DividedQuintic
variable {I : Type*} [Fintype I]

theorem local_orders (l f j k u contact G V phi : ℤ)
    (fk : 0 ≤ k) (fu : 0 ≤ u) (wl : l = 2*j-2*k-u)
    (ct : contact = f+2*j-k) (theta : 4*contact ≤ 2*j+2*u+phi)
    (det₁ : phi ≤ 2*j+8*G) (det₂ : phi ≤ 2*j+2*V) :
    l+f ≤ contact ∧ l+2*f ≤ 4*G ∧ l+2*f ≤ V ∧ 3*l+4*f ≤ phi := by
  omega

theorem single (s l G V b : ℤ) (pos : 0 < s)
    (dg : l ≤ 4*G) (dv : l ≤ V) (db : min l (6*s) ≤ b)
    (unitDet : min G b ≤ s)
    (phi : min (3*l) (b+2*V) ≤ 8*G) :
    3*l ≤ 8*s ∧ l ≤ b := by
  omega

theorem double (s l f G V b : ℤ) (nf : 0 ≤ f)
    (dv : l+2*f ≤ V) (db : min (16*s) l ≤ b)
    (exactG : 16*s ≤ b → G = 6*s+f)
    (phi : min (3*l+4*f) (b+2*V) ≤ 8*G) :
    l ≤ 16*s+2*f := by
  omega

theorem no_axes {d y g D k c : ℤ} (l C Y : I → ℤ)
    (ny : 0 ≤ y) (nD : 0 ≤ D)
    (cs : c = 2*d-4*y-2-k)
    (charges : ∀ i, 6*l i ≤ 3*C i+8*Y i)
    (sl : ∑ i, l i = 2*(3*d-4*y-g-1-k)-D)
    (sc : ∑ i, C i = 4*c) (sy : ∑ i, Y i = 4*y) :
    5*d-4*y-g ≤ 4*d+D := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => charges i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sl, sc, sy] at h
  omega

theorem one_axis {d y g D k c : ℤ} (l f C Y : I → ℤ)
    (ny : 0 ≤ y) (cs : c = 2*d-4*y-2-k) (bound : c ≤ d)
    (charges : ∀ i, 3*(l i+f i) ≤ 3*C i+8*Y i)
    (sl : ∑ i, l i = 2*(3*d-4*y-g-1-k)-D)
    (sf : ∑ i, f i = g)
    (sc : ∑ i, C i = 3*c) (sy : ∑ i, Y i = y) :
    5*d-4*y-g ≤ 4*d+D := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => charges i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sl, sf, sc, sy] at h
  omega

end DividedQuintic
