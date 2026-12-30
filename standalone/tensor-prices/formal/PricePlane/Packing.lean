module

public import PricePlane.Grid
public import PricePlane.Words

/-!
# Regrouping independent digits at the grid centers

The digit counts may depend on the direction. Neither the packing
bijection nor the error estimate needs a bound on the number of digits
or on the number of distinct old locations.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Fintype Real

variable {I C : Type*} (f : I → C) (m : I → ℕ)

def packDigits :
    ((i : I) → Fin (m i)) ≃ ((c : C) → (i : Slots f c) → Fin (m i.val)) :=
  (Equiv.piCongrLeft (fun i => Fin (m i)) (Equiv.sigmaFiberEquiv f)).symm.trans
    (Equiv.piCurry (fun c (i : Slots f c) => Fin (m i.val)))

variable [Fintype I] [DecidableEq C]

def packed (c : C) := ∏ i : Slots f c, m i.val

theorem digit_count [DecidableEq I] (c : C) :
    card ((i : Slots f c) → Fin (m i.val)) = packed f m c := by
  simp [card_pi,packed]

theorem packed_log (hm : ∀ i, 0 < m i) (c : C) :
    log (packed f m c) = ∑ i : Slots f c, log (m i.val) := by
  rw [packed,Nat.cast_prod,log_prod (fun i _ => Nat.cast_ne_zero.mpr (hm i.val).ne')]

theorem packed_sum [Fintype C] (hm : ∀ i, 0 < m i) (v : C → ℝ) :
    ∑ c, v c * log (packed f m c) = ∑ i, v (f i) * log (m i) := by
  rw [← Fintype.sum_fiberwise f (fun i => v (f i)*log (m i))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [packed_log f m hm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [i.property]

namespace Grid

variable {R K ε : ℝ} (x : I → Point)

def groupAt (K ε : ℝ) (i : I) : Cell K ε := locate K ε (x i)

theorem transport {d : I → ℕ} (hr : 0 ≤ R) (he : 0 < ε) (hx : ∀ i, Inside K (x i)) :
    ∑ i, length (R • x i) (R • center K ε (groupAt x K ε i)) * log (d i) ≤
      ε * R * ∑ i, log (d i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (rescale hr he (hx i)) (log_natCast_nonneg _)

theorem moment {d : I → ℕ} (hr : 0 ≤ R) (he : 0 < ε) (hx : ∀ i, Inside K (x i))
    (hm : ∀ i, 0 < m i) (hd : ∀ i, m i ≤ d i) (g : Point) :
    |(∑ i, projection g (R • x i) * log (m i)) -
      ∑ c, projection g (R • center K ε c) * log (packed (groupAt x K ε) m c)| ≤
      radius g * (ε*R) * ∑ i, log (d i) := by
  rw [packed_sum _ _ hm (fun c => projection g (R • center K ε c)),
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
  have hg : 0 ≤ radius g := sqrt_nonneg _
  refine mul_le_mul ((projection_bound _ _ _).trans
    (mul_le_mul_of_nonneg_left (rescale hr he (hx i)) hg)) ?_ (log_natCast_nonneg _) ?_
  · exact log_le_log (by exact_mod_cast hm i) (by exact_mod_cast hd i)
  · positivity

end Grid
end PhasePrices.Plane
