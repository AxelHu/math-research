import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Reduction at a periodic ground state

The input is a twice differentiable nonvanishing solution of the
specified scalar equation. The identities below are local, so no
periodicity is needed for this step of the proof.
-/

namespace BarrierFronts.Periodic

open Real

noncomputable section

def slope (φ : ℝ → ℝ) (z : ℝ) := 2 * deriv φ z / φ z

def weight (φ : ℝ → ℝ) (C z : ℝ) := 1 / (C * φ z ^ 2)

theorem ground_derivatives {φ : ℝ → ℝ} {C z u a B lam κ : ℝ}
    (h : HasDerivAt φ u z) (h' : HasDerivAt (deriv φ) a z)
    (hp : 0 < φ z) (hc : 0 < C)
    (he : -4*a+(1-κ*B)*φ z=lam*φ z) :
    HasDerivAt (slope φ) ((1-κ*B-lam-(slope φ z)^2)/2) z ∧
    HasDerivAt (weight φ C) (-(slope φ z * weight φ C z)) z := by
  constructor
  · have hh := (h'.const_mul 2).div h hp.ne'
    unfold slope
    convert hh using 1
    rw [h.deriv]
    have ha : a = (1-κ*B-lam)*φ z/4 := by linarith
    rw [ha]
    field_simp
    ring
  · have hh := (hasDerivAt_const z (1:ℝ)).div ((h.pow 2).const_mul C)
      (by change C * φ z ^ 2 ≠ 0; positivity)
    unfold weight slope
    convert hh using 1
    rw [h.deriv]
    norm_num
    field_simp

def lift (U p v : ℝ → ℝ) (t : ℝ) :=
  (1 + U (log t) + p (log t) * v (log t)) / t

theorem ground_identity {U p v : ℝ → ℝ} {t κ B lam q v' : ℝ}
    (ht : 0 < t)
    (hu : HasDerivAt U ((1-κ*B-lam-U (log t)^2)/2) (log t))
    (hp : HasDerivAt p (-(U (log t) * p (log t))) (log t))
    (hv : HasDerivAt v v' (log t)) :
    t^2 * (2 * deriv (lift U p v) t + lift U p v t ^ 2 + κ * ((B+q)/t^2)) =
      -lam + 2*p (log t)*v' + p (log t)^2 * v (log t)^2 + κ*q := by
  have hlo := Real.hasDerivAt_log ht.ne'
  have hs := ((hasDerivAt_const (log t) (1:ℝ)).add hu).add (hp.mul hv)
  have hd := (hs.comp t hlo).div (hasDerivAt_id t) ht.ne'
  have he : deriv (lift U p v) t = _ := hd.deriv
  rw [he,lift]
  simp only [Function.comp_apply,id,Pi.add_apply,Pi.mul_apply]
  field_simp
  ring

end

end BarrierFronts.Periodic
