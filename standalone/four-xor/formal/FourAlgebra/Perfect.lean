module

public import FourAlgebra.Alternating

@[expose] public section

/-!
# The alternating pairing separates points
-/

namespace FourAlgebra

open Matrix

variable {n : ℕ}

theorem pairing_add_left (H : Mat n) (x y z : Space n) :
    pairing H (x+y) z = pairing H x z + pairing H y z := by
  unfold pairing localPair
  simp only [Pi.add_apply, add_dotProduct, mul_add, Finset.sum_add_distrib, embed_add]

theorem pairing_add_right (H : Mat n) (x y z : Space n) :
    pairing H x (y+z) = pairing H x y + pairing H x z := by
  unfold pairing localPair
  simp only [Pi.add_apply, Matrix.mulVec_add, dotProduct_add, mul_add,
    Finset.sum_add_distrib, embed_add]

def form (H : Mat n) : Space n →+ Space n →+ Phase :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (pairing H x) (pairing_add_right H x))
    (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      exact pairing_add_left H x y z)

theorem form_apply (H : Mat n) (x y : Space n) :
    form H x y = pairing H x y := rfl

/-- Test the right radical on the single-coordinate basis at site i.
Embedding a numerator into the common phase group is injective. -/
theorem pairing_separates_right {H : Mat n} (hs : H * H = -1)
    {y : Space n} (h : ∀ x, pairing H x y = 0) : y = 0 := by
  let v := rep y
  have h0 (i : Site) (a : Side) (r : Fin n) :
      ((H *ᵥ v i a) r : RingAt i) = 0 := by
    have he := h (reduce (basis i a r))
    rw [← reduce_rep y, pair_left, ← embed_zero i] at he
    have hz := embed_injective i he
    change ((sign a * (H *ᵥ v i a) r : ℤ) : RingAt i) = 0 at hz
    by_cases ha : a = 0 <;> simpa [sign, ha] using hz
  funext i a r
  have he : ((H *ᵥ H *ᵥ v i a) r : RingAt i) = 0 := by
    change ((∑ s, H r s * ((H *ᵥ v i a) s) : ℤ) : RingAt i) = 0
    simp only [Int.cast_sum, Int.cast_mul, h0, mul_zero, Finset.sum_const_zero]
  rw [Matrix.mulVec_mulVec, hs, Matrix.neg_mulVec, Matrix.one_mulVec,
    Pi.neg_apply, Int.cast_neg, neg_eq_zero] at he
  change (((y i a r).cast : ℤ) : RingAt i) = 0 at he
  rw [ZMod.intCast_zmod_cast] at he
  exact he

theorem form_injective {H : Mat n} (hh : Hᵀ = -H) (hs : H * H = -1) :
    Function.Injective (form H) := by
  intro x y h
  apply sub_eq_zero.mp
  apply pairing_separates_right hs
  intro v
  have hz : form H (x-y) = 0 := by rw [map_sub, h, sub_self]
  have hr : pairing H (x-y) v = 0 := DFunLike.congr_fun hz v
  have he := pairing_alternating hh (v+(x-y))
  rw [pairing_add_left, pairing_add_right, pairing_add_right, hr,
    pairing_alternating hh, pairing_alternating hh] at he
  simpa using he

end FourAlgebra
