module
public import CommutingLifts.Families

/-!
# Self-adjointness of the derivative
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I]

lemma delta_add (A B X Y V W : Matrix I I K) :
    delta A B (X+V) (Y+W) = delta A B X Y + delta A B V W := by
  simp only [delta,add_mul,mul_add]
  ac_rfl

lemma delta_smul (A B X Y : Matrix I I K) (r : K) :
    delta A B (r • X) (r • Y) = r • delta A B X Y := by
  simp only [delta,mul_smul_comm,smul_mul_assoc,smul_add]

def linearPart (A : Triple I K) : Triple I K →ₗ[K] Triple I K where
  toFun := tangent A
  map_add' X Y := by
    simp only [tangent,Prod.fst_add,Prod.snd_add,delta_add,Prod.mk_add_mk]
  map_smul' r X := by
    simp only [tangent,Prod.smul_fst,Prod.smul_snd,delta_smul,RingHom.id_apply,Prod.smul_mk]

lemma trace_delta (A B X Y Z : Matrix I I K) :
    trace (delta A B X Y * Z) =
      trace (X * (B * Z + Z * B)) + trace (Y * (Z * A + A * Z)) := by
  simp only [delta,add_mul,mul_add,trace_add,← mul_assoc]
  rw [← trace_mul_cycle Y Z A,← trace_mul_cycle X Z B]
  simp only [mul_assoc,add_assoc,add_comm,add_left_comm]

theorem tangent_symmetric (A X Z : Triple I K) :
    pair (tangent A X) Z = pair X (tangent A Z) := by
  simp only [pair,tangent,trace_delta]
  simp only [delta,mul_add,trace_add]
  ac_rfl

end
end CommutingLifts
