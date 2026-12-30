module

public import PriceReading.Helly
public import Mathlib.GroupTheory.Index

/-! Exact increment of the projection entropy of a finite group code. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Reading

open AddSubgroup
variable {G A B : Type*} [AddGroup G] [AddGroup A] [AddGroup B]
  (f : G →+ A) (b : G →+ B)


/-- Kernel of the extended projection. -/
def jointKernel : (f.prod b).ker ≃ (b.domRestrict f.ker).ker where
  toFun x :=
    ⟨⟨x.1, congrArg Prod.fst (AddMonoidHom.mem_ker.mp x.2)⟩,
      congrArg Prod.snd (AddMonoidHom.mem_ker.mp x.2)⟩
  invFun x := ⟨x.1.1, show (f x.1, b x.1) = (0,0) from
    Prod.ext (AddMonoidHom.mem_ker.mp x.1.2) (AddMonoidHom.mem_ker.mp x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite G]

/-- The additional register contributes its image on the kernel of
the old projection. All groups may be noncommutative. -/
theorem projection_card :
    Nat.card (f.prod b).range = Nat.card f.range * Nat.card (b.domRestrict f.ker).range := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (f.prod b).ker))
  rw [card_ker_mul_card_range, Nat.card_congr (jointKernel f b),
    mul_left_comm, card_ker_mul_card_range, mul_comm, card_ker_mul_card_range]

def info {H D : Type*} [AddGroup H] [AddGroup D] (p : H →+ D) :=
  log (Nat.card p.range : ℝ)

variable [Finite A] [Finite B]

theorem projection_info : info (f.prod b) = info f + info (b.domRestrict f.ker) := by
  unfold info
  rw [projection_card, Nat.cast_mul]
  exact log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem projection_equal_iff :
    info (f.prod b) = info f ↔ ∀ x, f x = 0 → b x = 0 := by
  rw [projection_info, add_eq_left]
  have hp : (1:ℝ) ≤ Nat.card (b.domRestrict f.ker).range :=
    Nat.one_le_cast.mpr Nat.card_pos
  have hn : (Nat.card (b.domRestrict f.ker).range : ℝ) ≠ 0 := by linarith
  have hm : (Nat.card (b.domRestrict f.ker).range : ℝ) ≠ -1 := by linarith
  simp only [info, log_eq_zero, hn, hm, false_or, or_false, Nat.cast_eq_one, card_eq_one]
  constructor
  · intro h x hx
    have hm : b x ∈ (b.domRestrict f.ker).range :=
      AddMonoidHom.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩
    rw [h] at hm
    exact hm
  · intro h
    apply le_bot_iff.mp
    rintro _ ⟨x,rfl⟩
    exact h x.1 x.2

end Reading
end PhasePrices
