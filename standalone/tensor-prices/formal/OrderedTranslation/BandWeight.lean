module

public import OrderedTranslation.Carries

@[expose] public section

/-!
# Polynomiality of the original band on the whole dual
-/

namespace OrderedPhases.Translation

open Calculus

variable {p : ℕ} [Fact p.Prime] {X : Type*} [AddGroup X]

theorem letter_weight :
    Weight Calculus.next 0 (fun n => u (n : ZMod p)) := by
  have hb : ∀ n : ℕ, B (n : ZMod p) = B (1 : ZMod p) ^ n := by
    intro n
    induction n with
    | zero => simp [B,u_zero,A_zero]
    | succ n ih => rw [Nat.cast_succ,B_add,ih,pow_succ]
  have he : (fun n : ℕ => u (n : ZMod p)) =
      (fun n : ℕ => B (1 : ZMod p) ^ n) * (fun n : ℕ => a p ^ n)⁻¹ := by
    funext n
    rw [Pi.mul_apply,Pi.inv_apply,← A_nat,← hb,B,mul_inv_cancel_right]
  rw [he]
  exact (weight_power (Subgroup.mem_top _)).mul (weight_power (Subgroup.mem_top _)).inv

theorem piece_weight {d : Piece p} (hd : d ∈ Newton.terms letter) :
    Weight (addStep (ZMod p)) 0 (fun s => (N (ZMod p)).subtype (Newton.atom d s)) := by
  have hm := coefficient (N (ZMod p)).subtype (fun n => letter (n : ZMod p))
    (b := 0) letter_weight p d hd
  have h := atom_weight (power_gain p) (index_lt _ p d hd) hm
  simp only [Newton.atom,map_pow]
  exact h

theorem band_weight {F : Functions X p} (hf : F ∈ band X p) :
    Weight (addStep (Dual X p)) 0 F := by
  induction hf using Subgroup.closure_induction with
  | one => exact weight_one _ _
  | mul f g _ _ ha hb => exact ha.mul hb
  | inv f _ ha => exact ha.inv
  | mem f hf =>
    obtain ⟨d,hd,x,t,rfl⟩ := hf
    let proj : Dual X p → ZMod p := fun ℓ => (t : ZMod p) * ℓ x
    exact ((piece_weight hd).pull proj proj (t := addStep _) (by
      intro j ℓ
      simp [addStep,proj,mul_add])).map (dilation (↑t⁻¹))

end OrderedPhases.Translation
