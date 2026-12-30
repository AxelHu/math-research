module
public import CommutingLifts.WittStabilizer

/-!
# Extension of a coadjoint character at a square-zero operator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Multiplier Tensor

variable {K μ I : Type*} [Field K] [CharP K 2] [CommGroup μ] [Fintype I] [LinearOrder I]
variable {T Y : Matrix I I (WTwo 2 K)} {G H J : (Matrix I I (WTwo 2 K))ˣ}

variable {X : Matrix I I K}


variable (χ : TraceData K μ)

/-- For a square-zero residual operator, the two exponents coincide.
The comparison turns into multiplicativity on the stabilizer. -/
theorem value_mul (ht : first T * first T = 0) (hT : Chosen (first T) (snd T))
    (g h : stabilizer T X) :
    value χ T X (g*h).val (witness (g*h)) =
      value χ T X g.val (witness g) * value χ T X h.val (witness h) := by
  have hn : IsNilpotent (first T) := ⟨2,by rw [sq,ht]⟩
  have hs : g.val.val * h.val.val = (g*h).val.val * deep 0 := by
    rw [deep,add_zero,add_zero,mul_one,Subgroup.coe_mul,Units.val_mul]
  have ha : Commute (first T) (first (0 : Matrix I I (WTwo 2 K))) := by
    rw [map_zero]
    exact Commute.zero_right _
  have hr := compare χ hn hT h.property.1 hs ha (witness_spec g)
    (witness_spec h) (witness_spec (g*h))
  dsimp only at hr
  rw [replaceT,ht,add_zero,map_zero,zero_mul,trace_zero,psi_zero,mul_one,
    mul_assoc] at hr
  exact mul_left_cancel hr

/-- The character constructed on the inverse image of the stabilizer. -/
def extension (X : Matrix I I K) (ht : first T * first T = 0)
    (hT : Chosen (first T) (snd T)) : stabilizer T X →* μ :=
  MonoidHom.mk' (fun g => value χ T X g.val (witness g)) (value_mul χ ht hT)

lemma reduce_deep (h : G.val = deep Y) : reduce G = 1 := by
  apply Units.ext
  change first G.val = 1
  rw [h,kernel_first]

theorem extension_kernel (ht : first T * first T = 0) (hT : Chosen (first T) (snd T))
    (g : stabilizer T X) (he : g.val.val = deep Y) :
    extension χ X ht hT g = χ.psi (trace (X * first Y)) := by
  have hd := witness_spec g
  rw [reduce_deep he,move_one] at hd
  have hc := Network.of_bracket hd
  have hn : IsNilpotent (first T) := ⟨2,by rw [sq,ht]⟩
  change value χ T X g.val (witness g) = _
  rw [value,cochain,reduce_deep he,he,kernel_val,rho_nilpotent χ
    (hc.isNilpotent_mul_right hn),one_mul,w,eta,hT _ hd,hd,q_zero_right,move_one,
    q_zero_right,r_kernel,add_zero,add_zero,add_zero,χ.psi_sq,trace_mul_comm]
  rfl

/-- The whole commuting part of the first congruence kernel lies in the subgroup. -/
lemma kernel_mem (hc : Commute T G.val) (h : G.val = deep Y) :
    G ∈ stabilizer T X := by
  refine ⟨hc,0,?_⟩
  rw [reduce_deep h,move_one,bracket,mul_zero,zero_mul,add_zero]

end WittCoordinates

end
end CommutingLifts
