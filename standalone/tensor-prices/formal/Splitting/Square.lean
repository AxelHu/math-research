module
public import Splitting.Dual

/-!
# Integral sharp upper bounds for the Euler classes of three and four layers
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Four

def scale (k : ℤ) (x : Weight) : Weight := (k * x.1, k * x.2)

def shift (l x : Four) (k : ℤ) : Four :=
  ⟨l.a - scale k x.a, l.b - scale k x.b, l.c - scale k x.c, l.d - scale k x.d⟩

set_option maxHeartbeats 800000 in
theorem complete_square (l x : Four) :
    (shift l.dual x 2).q = l.dual.q + 4 * x.q - 2 * l.pairing x := by
  simp only [shift, dual, pairing, dotPair, q, form, euler, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, scale]
  ring

set_option maxHeartbeats 800000 in
theorem complete_square_three (l x : Four) (hz : x.d = 0) :
    (shift l.dualThree x 4).q = l.dualThree.q + 16 * x.q - 12 * l.pairing x := by
  simp only [shift, dualThree, pairing, dotPair, q, form, euler, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, scale, hz, Prod.fst_zero,
    Prod.snd_zero]
  ring

theorem pairing_le_three (x l : Four) (h : x.q = 1) (hbound : l.dual.q ≤ 4)
    (hodd : l.dual.q = 4 → ¬ l.dual.evenEntries) : l.pairing x ≤ 3 := by
  let u := shift l.dual x 2
  have h0 : 0 ≤ u.q := form_nonneg _ _ _ _
  have hid : u.q = l.dual.q + 4 * x.q - 2 * l.pairing x := complete_square _ _
  by_contra! hlt
  have hz : u.q = 0 := by omega
  apply hodd (by omega)
  have hzero := form_zero u.a u.b u.c u.d hz
  simp only [u, shift, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, scale, Prod.fst_zero, Prod.snd_zero] at hzero
  unfold evenEntries evenPair
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

theorem pairing_le_two (x l : Four) (h : x.q = 1) (hz : x.d = 0)
    (hbound : l.dualThree.q ≤ 15) : l.pairing x ≤ 2 := by
  have h0 : 0 ≤ (shift l.dualThree x 4).q := form_nonneg _ _ _ _
  rw [complete_square_three _ _ hz] at h0
  omega

theorem dual_bound (x : Four) (h : x.q = 1) (i j k m n : Fin 3) :
    (piece i j k m n).pairing x ≤ 3 :=
  pairing_le_three x _ h (dual_table i j k m n).1 (dual_table i j k m n).2

theorem dual_bound_three (x : Four) (h : x.q = 1) (hz : x.d = 0) (i j k m : Fin 3) :
    (piece i j k m i).pairing x ≤ 2 :=
  pairing_le_two x _ h hz (dual_three_table i j k m)

end Four

end
end PhasePrices.Splitting
