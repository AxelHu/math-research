import RealMultipliers.RailActions

/-! The exact derivative of a slot at a real argument, including the
contribution of both halves of the guard. -/
noncomputable section
namespace RealMultipliers.Example
open Letter Keys Masks
variable {r b c z : ℝ} {S : Finset ℕ} {ℓ : ℕ}

def slot (ℓ : ℕ) (e : Bool) (x : Key S) : List Letter :=
  front ℓ R F G e x ++ List.replicate (ℓ+3) R

def pole (r b : ℝ) (ℓ : ℕ) (x : Key S) : ℝ :=
  b + mass (leftWeight b r ℓ S) x.2

def shift (r c : ℝ) (x : Key S) : ℝ :=
  mass (rightWeight c r S) (keyed x.1 x.2)

def marker (r c : ℝ) (e s : Bool) : ℝ := if e = s then c else r*c

def base (r c : ℝ) (e : Bool) (x : Key S) : ℝ :=
  marker r c e x.1 + r^2 * shift r c x

theorem pole_eq (hS : ∀ i : S, i.val < ℓ) (x : Key S) (r b : ℝ) :
    leftSum r b ℓ (signal x.2) = pole r b ℓ x := by
  unfold leftSum
  rw [weighted_signal hS x.2 (fun i => b * r^(ℓ-i))]
  rfl

theorem shift_eq (hS : ∀ i : S, i.val < ℓ) (x : Key S) (r c : ℝ) :
    rightSum r c ℓ (signal (keyed x.1 x.2)) = shift r c x :=
  weighted_signal hS _ (fun i => c*r^i)

theorem slot_code (ℓ : ℕ) (e : Bool) (x : Key S) :
    slot ℓ e x =
      List.replicate (ℓ+3) R ++
        ((railCode ℓ F (signal x.2) ++ [F]) ++
          ((if e = x.1 then [G,R] else [R,G]) ++
            (railCode ℓ G (signal (keyed x.1 x.2)) ++ List.replicate (ℓ+3) R))) := by
  unfold slot front
  rw [left_code, right_code]
  by_cases h : e = x.1 <;> simp [center, h]

namespace Parameters
variable (A : Parameters r b c)
include A

theorem pole_bounds (hS : ∀ i : S, i.val < ℓ) (x : Key S) :
    0 < pole r b ℓ x ∧ pole r b ℓ x ≤ 1 := by
  have hr := A.pos
  have hb := A.first
  exact ⟨by rw [← pole_eq hS]; exact left_sum_pos hr hb _ _,
    (add_le_add le_rfl (mass_le (X := leftWeight b r ℓ S)
      (fun _ => by unfold leftWeight; positivity) x.2)).trans (left_bound hr hb A.left.le hS)⟩

theorem base_nonnegative (e : Bool) (x : Key S) : 0 ≤ base r c e x := by
  have hr := A.pos
  have hc := A.second
  have ht : 0 ≤ shift r c x :=
    mass_nonneg (fun _ => by unfold rightWeight; positivity) _
  unfold base marker
  split <;> positivity

theorem slot_derivative (hS : ∀ i : S, i.val < ℓ) (e : Bool) (x : Key S) (hz : 0 ≤ z) :
    deriv (word (maps r b c) (slot ℓ e x)) z =
      ((r^(4*ℓ+9) / (1 + pole r b ℓ x * (base r c e x + r^(2*ℓ+5)*z))^2 : ℝ) : ℂ) := by
  have hr := A.pos
  have hb := A.base_nonnegative e x
  have he := (action_center r b c _ e x.1).append
    ((right_action r b c _ ℓ (signal (keyed x.1 x.2))).append (action_repeat r b c z (ℓ+3)))
  rw [shift_eq hS] at he
  have hval : (if e = x.1 then c else r*c) + r^2*(r^ℓ * (r^(ℓ+3)*z) + shift r c x) =
      base r c e x + r^(2*ℓ+5)*z := by
    unfold base marker
    rw [show 2*ℓ+5 = 2 + ℓ + (ℓ+3) by omega, pow_add r (2+ℓ), pow_add r 2]
    ring
  rw [hval] at he
  have hleft := left_action A (show 0 ≤ base r c e x + r^(2*ℓ+5)*z by positivity)
    ℓ (signal x.2)
  rw [pole_eq hS] at hleft
  have hall := (action_repeat r b c _ (ℓ+3)).append (hleft.append he)
  rw [slot_code, hall.derivative.deriv]
  congr 1
  rw [show 4*ℓ+9 = (ℓ+3) + ((ℓ+1) + (2 + (ℓ + (ℓ+3)))) by omega]
  simp only [pow_add]
  ring

end Parameters
end RealMultipliers.Example
