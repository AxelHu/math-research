import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-!
# The determinant obstruction on each eigenspace

If the commutation parameter squares to -1, the determinant forces
a dimension divisible by four.
-/

noncomputable section
namespace KleinGame.Lower

open Module

private theorem exponent_four {z : ℂ} (h : z ^ 2 = -1) {n : ℕ} (hn : z^n = 1) :
    4 ∣ n := by
  have hm : (-1 : ℂ) ≠ 1 := by norm_num
  have ha : (-1 : ℂ)^n = 1 := by
    rw [← h, ← pow_mul, Nat.mul_comm, pow_mul, hn, one_pow]
  obtain ⟨m,rfl⟩ := (neg_one_pow_eq_one_iff_even hm).mp ha
  rw [← two_mul, pow_mul, h] at hn
  obtain ⟨k,hk⟩ := (neg_one_pow_eq_one_iff_even hm).mp hn
  exact ⟨k, by omega⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem nonsingular (A : End ℂ V) (ha : Function.Injective A) :
    LinearMap.det A ≠ 0 :=
  fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr ha)

theorem twisted (A B : End ℂ V) (ha : Function.Injective A) (hb : Function.Injective B)
    {z : ℂ} (hz : z^2 = -1) (he : A * B = z • (B * A)) :
    4 ∣ finrank ℂ V := by
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_smul, map_mul, map_mul, mul_comm (LinearMap.det A)] at hd
  apply exponent_four hz
  exact mul_right_cancel₀ (mul_ne_zero (nonsingular B hb) (nonsingular A ha))
    (by rw [one_mul]; exact hd.symm)

omit [FiniteDimensional ℂ V] in
private theorem preserves (A C : End ℂ V) (ha : Commute C A) (z : ℂ) :
    ∀ x ∈ C.eigenspace z, A x ∈ C.eigenspace z := by
  intro x hx
  rw [End.mem_eigenspace_iff] at hx ⊢
  change (C * A) x = _
  rw [ha.eq, End.mul_apply, hx, map_smul]

theorem sector (A B C : End ℂ V) (ha : Function.Injective A) (hb : Function.Injective B)
    (hc : Commute C A) (hd : Commute C B) (he : A * B = C * (B * A))
    {z : ℂ} (hz : z^2 = -1) : 4 ∣ finrank ℂ (C.eigenspace z) := by
  let S := C.eigenspace z
  let P : End ℂ S := A.restrict (preserves A C hc z)
  let Q : End ℂ S := B.restrict (preserves B C hd z)
  have hu : Function.Injective P := fun _ _ h => Subtype.ext (ha (congrArg Subtype.val h))
  have hv : Function.Injective Q := fun _ _ h => Subtype.ext (hb (congrArg Subtype.val h))
  apply twisted P Q hu hv hz
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (A * B) (x : V) = z • ((Q (P x) : S) : V)
  rw [he]
  exact End.mem_eigenspace_iff.mp (Q (P x)).property

end KleinGame.Lower
