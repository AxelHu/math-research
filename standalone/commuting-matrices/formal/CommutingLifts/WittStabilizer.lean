module
public import CommutingLifts.WittRatio
public import CommutingLifts.Stabilizer

/-!
# The subgroup above the coadjoint stabilizer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Multiplier Tensor

variable {K μ I : Type*} [Field K] [CharP K 2] [CommGroup μ] [Fintype I] [LinearOrder I]
variable {T Y : Matrix I I (WTwo 2 K)} {G H J : (Matrix I I (WTwo 2 K))ˣ}

variable {X : Matrix I I K}

/-- The inverse image of the coadjoint stabilizer, written by
the equivalent linear equation. -/
def stabilizer (T : Matrix I I (WTwo 2 K)) (X : Matrix I I K) :
    Subgroup (Matrix I I (WTwo 2 K))ˣ where
  carrier := {G | Commute T G.val ∧ ∃ D, bracket (first T) D = move (reduce G) X}
  one_mem' := by
    refine ⟨Commute.one_right _,0,?_⟩
    rw [map_one,move_one,bracket,mul_zero,zero_mul,add_zero]
  mul_mem' := by
    intro A B ha hb
    obtain ⟨ha,D,hd⟩ := ha
    obtain ⟨hb,E,he⟩ := hb
    refine ⟨ha.mul_right hb,E + act (reduce B) D,?_⟩
    rw [map_mul]
    exact composed_witness (central hb).first hd he
  inv_mem' := by
    intro A ha
    obtain ⟨ha,D,hd⟩ := ha
    refine ⟨ha.units_inv_right,act (reduce A)⁻¹ D,?_⟩
    rw [map_inv,← act_bracket _ _ (central ha).first.units_inv_right,hd]
    apply add_right_cancel (b := move (reduce A)⁻¹ X)
    rw [matrix_twice (move _ _),← move_prod,mul_inv_cancel,move_one]

theorem mem_stabilizer :
    G ∈ stabilizer T X ↔
    Commute T G.val ∧ ∀ C, Commute (first T) C →
      trace (X * act (reduce G)⁻¹ C) = trace (X * C) :=
  and_congr_right fun _ => stabilizes _ _ _

def witness (g : stabilizer T X) : Matrix I I K := g.property.2.choose

lemma witness_spec (g : stabilizer T X) :
    bracket (first T) (witness g) = move (reduce g.val) X := g.property.2.choose_spec

end WittCoordinates

end
end CommutingLifts
