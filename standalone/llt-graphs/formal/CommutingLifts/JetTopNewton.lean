module
public import CommutingLifts.JetTopAdjacent
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Field.Basic

/-!
# Newton interpolation at independent rows and separation at the last two possible degrees
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

namespace Tensor
variable {K A I : Type*} {r : ℕ} [Field K] {u : Fin r → K}

def newton (u : Fin r → K) (c l : Fin r) : K :=
  ∏ j ∈ Iio l, (u c - u j)

lemma newton_ne (hu : Function.Injective u) (c l : Fin r) :
    newton u c l ≠ 0 ↔ l ≤ c := by
  unfold newton
  rw [prod_ne_zero_iff]
  constructor
  · intro h
    exact le_of_not_gt fun lt => h c (mem_Iio.mpr lt) (sub_self _)
  · intro le j hj
    exact sub_ne_zero.mpr (hu.ne (ne_of_gt (lt_of_lt_of_le (mem_Iio.mp hj) le)))

lemma newton_adjacent (hu : Function.Injective u) {c l : Fin r}
    (adj : c.val = l.val + 1) :
    newton u c l / newton u c c = (u c - u l)⁻¹ := by
  have step : Iio c = insert l (Iio l) := by
    ext j
    simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hi := (newton_ne hu c l).mpr (by omega)
  have e : newton u c c = (u c - u l) * newton u c l := by
    unfold newton
    rw [step, prod_insert (by simp)]
  rw [e, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hi, one_mul]

def mode (a : A × Fin r) : ℕ := a.2.val

def interpolation (u : Fin r → K) (a b : A × Fin r) : K :=
  if a.1 = b.1 then newton u a.2 b.2 / newton u a.2 a.2 else 0

theorem interpolation_tri (hu : Function.Injective u) :
    Tri mode (interpolation (A := A) u) := by
  constructor
  · intro a
    simp [interpolation, div_self ((newton_ne hu _ _).mpr le_rfl)]
  · rintro ⟨i, c⟩ ⟨j, l⟩ ne
    simp only [interpolation] at ne
    by_cases ij : i = j
    · subst j
      rw [ite_eq_left rfl] at ne
      have le := (newton_ne hu c l).mp (fun h => ne (by rw [h, zero_div]))
      rcases lt_or_eq_of_le le with h|h
      · exact Or.inr h
      · exact Or.inl (by rw [h])
    · exact False.elim (ne (ite_eq_right ij))

variable [Fintype I] [Fintype A] {F : (I → A × Fin r) → K}
  {μ : (A × Fin r → ℕ) → ℕ}

theorem newton_next (hu : Function.Injective u) (hf : Fixed F μ)
    (i : A) {c l : Fin r} (adj : c.val = l.val + 1) (v : I → A × Fin r)
    (hv : ∀ d, μ d + d (i,l) = total d v + d (i,c)) :
    mixed (interpolation u) F v = step (i,c) (i,l) F v * (u c - u l)⁻¹ := by
  rw [next_coefficient (interpolation_tri hu) hf (a := (i,c)) (b := (i,l)) adj _ hv]
  simp only [interpolation, ite_true, newton_adjacent hu adj]

theorem newton_extreme (hu : Function.Injective u) (hf : Fixed F μ)
    (extreme : ∀ v, total mode v < μ mode → mixed (interpolation u) F v = 0)
    (i : A) {c l : Fin r} (adj : c.val = l.val + 1) :
    step (i,c) (i,l) F = 0 := by
  apply adjacent_vanish (interpolation_tri hu) hf extreme (a := (i,c)) (b := (i,l)) adj
  simp only [interpolation, ite_true, newton_adjacent hu adj]
  exact inv_ne_zero (sub_ne_zero.mpr (hu.ne (by omega)))
end Tensor

end JetTop

end
end CommutingLifts
