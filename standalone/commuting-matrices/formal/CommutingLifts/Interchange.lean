module
public import CommutingLifts.Eta

/-!
# Transformation under a commuting lift
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

variable {T U : Matrix I I K} {H : (Matrix I I K)ˣ} {V : Matrix I I K}

/-- The two equalities for a pair of commuting Witt matrices. -/
structure Central (T U : Matrix I I K) (H : (Matrix I I K)ˣ) (V : Matrix I I K) : Prop where
  first : Commute T H.val
  second : prod₂ H V T U = prod₂ T U H V

theorem interchange (h : Central T U H V) (D : Matrix I I K) :
    r H V (T*D) + d T U (act H D) = d T U D + r H V (D*T) := by
  have he := d_mul H V T U ((H⁻¹).val * D)
  rw [← h.first.eq,h.second,d_mul,Units.mul_inv_cancel_left] at he
  have ht : T * ((H⁻¹).val * D) = (H⁻¹).val * (T*D) := by
    conv => lhs; rw [← Units.inv_mul_cancel_left H (T * ((H⁻¹).val * D))]
    rw [← mul_assoc H.val T,h.first.eq.symm,mul_assoc T H.val,Units.mul_inv_cancel_left]
  rw [ht,mul_assoc (H⁻¹).val D T] at he
  exact he.symm

theorem eta_change (h : Central T U H V) (D : Matrix I I K) :
    r H V (bracket T D) = eta T U D + eta T U (act H D) := by
  have he := interchange h D
  have hi : q (T*D) (T*D) = q (T*act H D) (T*act H D) := by
    rw [← act_T H D h.first]
    exact (e_act H (T*D)).symm
  have hr : act H (D*T) = act H D * T := by rw [act_mul,act_fixed H h.first]
  rw [bracket,r_polar,hr,act_T H D h.first]
  simp only [eta,bracket,q_add_right,hi]
  have hh : r H V (T*D) + r H V (D*T) = d T U D + d T U (act H D) := by
    apply add_right_cancel (b := d T U (act H D))
    rw [add_right_comm,he,add_assoc,CharTwo.add_self_eq_zero,add_zero,
      add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [hh]
  ring_nf
  simp [CharTwo.two_eq_zero]

end Multiplier

end
end CommutingLifts
