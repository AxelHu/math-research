module

public import FourGame.Main

@[expose] public section

/-!
# Perfection from left nondegeneracy

For finite groups a simple double character sum shows that injectivity
of an alternating pairing suffices for the construction. This is useful
when a concrete construction verifies only the kernel condition.
-/

noncomputable section

namespace FourGame

open Finset

variable {G : Type*} [AddCommGroup G]

theorem cis_injective : Function.Injective cis :=
  Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)

theorem sum_char_zero [Fintype G] (χ : G →+ Angle) (h : χ ≠ 0) :
    ∑ x, cis (χ x) = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, χ a ≠ 0 := by
    by_contra! hc
    exact h (AddMonoidHom.ext hc)
  have he : (∑ x, cis (χ x)) = cis (χ a) * ∑ x, cis (χ x) := by
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft (-a))
    intro x
    change cis (χ x) = cis (χ a) * cis (χ (-a+x))
    rw [← cis_add, ← map_add, add_neg_cancel_left]
  have hz : (1 - cis (χ a)) * (∑ x, cis (χ x)) = 0 := by
    rw [sub_mul, one_mul, ← he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (fun hh => ha (cis_injective (hh.symm.trans cis_zero.symm))))

theorem symplectic_of_injective [Finite G] (A : Pairing G)
    (halt : ∀ x, A x x = 0) (hi : Function.Injective A) : Symplectic A := by
  classical
  let := Fintype.ofFinite G
  refine ⟨halt,hi,?_⟩
  intro χ
  by_contra! hn
  let f := fun x y => cis (A x y - χ y)
  have left (x) : (∑ y, f x y) = 0 :=
    sum_char_zero (A x - χ) (sub_ne_zero.mpr (hn x))
  have right (y) (hy : y ≠ 0) : (∑ x, f x y) = 0 := by
    have hz : A.flip y ≠ 0 := by
      intro hc
      apply hy
      apply hi
      apply AddMonoidHom.ext
      intro x
      have hxy : A x y = 0 := DFunLike.congr_fun hc x
      have he := halt (x+y)
      rw [map_add A, AddMonoidHom.add_apply, map_add, map_add, hxy, halt, halt,
        add_zero, add_zero, zero_add] at he
      rw [he, map_zero]
      rfl
    unfold f
    simp only [sub_eq_add_neg, cis_add, ← sum_mul]
    exact (congrArg (fun c => c * cis (-χ y)) (sum_char_zero (A.flip y) hz)).trans
      (zero_mul _)
  have he := sum_comm (s := univ) (t := univ) (f := f)
  simp only [left, sum_const_zero] at he
  rw [sum_eq_single (0 : G) (fun y _ hy => right y hy) (by simp)] at he
  simp [f, cis_zero] at he
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') he.symm

end FourGame
