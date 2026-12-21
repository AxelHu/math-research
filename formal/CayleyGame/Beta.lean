import CayleyGame.Modular

/-!
# The normalized mixed array

Taking a mixed difference of the four-term system eliminates the
pure arrays. The resulting identity is a cocycle equation on each
abelian subgroup. The order of the factors matters on the full group.
-/

namespace CayleyGame

variable {H R : Type*} [Group H] [CommRing R]

structure ArrayLaw (H R : Type*) [Group H] [CommRing R] where
  b : H → H → R
  left : ∀ u, b 1 u = 0
  right : ∀ i, b i 1 = 0
  law : ∀ d i u, b (d*i) u = b d u + b i (d*u) - b i d

namespace ArrayLaw

def reduce {S : Type*} [CommRing S] (b : ArrayLaw H R) (f : R →+* S) : ArrayLaw H S where
  b x y := f (b.b x y)
  left u := by rw [b.left, map_zero]
  right i := by rw [b.right, map_zero]
  law d i u := by rw [b.law, map_sub, map_add]

def pull {G : Type*} [Group G] (b : ArrayLaw H R) (f : G →* H) : ArrayLaw G R where
  b x y := b.b (f x) (f y)
  left u := by rw [map_one, b.left]
  right i := by rw [map_one, b.right]
  law d i u := by rw [map_mul, map_mul, b.law]

end ArrayLaw

/-- A binary array nonzero on the diagonal of every involution. -/
structure BinaryLaw (H : Type*) [Group H] extends ArrayLaw H (ZMod 2) where
  diag : ∀ d, d ^ 2 = 1 → d ≠ 1 → b d d = 1

namespace Normalized

open Row

variable (m : ℕ) [DecidableEq H] (v : List (Row H))

def A (i j : H) : ZMod m := mixed (delta (E i)) (delta (E j)) v
def B (i u : H) : ZMod m := mixed (delta (E i)) (delta (O u)) v
def D (u t : H) : ZMod m := mixed (delta (O u)) (delta (O t)) v

def β (i u : H) : ZMod m := B m v i u - B m v i 1 - B m v 1 u + B m v 1 1

variable {v m} {k : ℤ}
    (hc : Counts v k)
    (ht : ∀ a t u, t ≠ u → (m : ℤ) ∣ mixed (delta t) (delta u) (v.map (question a)))

omit [Group H] in
include hc in
lemma swap (m : ℕ) (i j : H) (hij : i ≠ j) :
    A m v i j + A m v j i = (k : ZMod m)^2 := by
  rw [A, A, ← Int.cast_add, mixed_swap _ _ (delta_disjoint (by simp [hij])),
      hc.1, hc.1, Int.cast_mul, pow_two]

include hc ht in
lemma cross (i u d : H) (hd : d ≠ 1) :
    A m v i (d*i) + D m v u (d*u) + B m v i (d*u) - B m v (d*i) u = (k : ZMod m)^2 := by
  have he := ht (u⁻¹ * i) i (d*i) (by simpa [eq_comm] using hd)
  have hh : d*u*(u⁻¹*i) = d*i := by rw [mul_assoc, mul_inv_cancel_left]
  rw [mixed_map, split_question (mul_inv_cancel_left u i), split_question hh,
      mixed_add_left, mixed_add_right, mixed_add_right] at he
  have hs := mixed_swap _ _
    (delta_disjoint (show O u ≠ E (d*i) by simp)) v
  rw [hc.2, hc.1] at hs
  have hh' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr he
  have hs' := congrArg (fun t : ℤ => (t : ZMod m)) hs
  dsimp only at hs'
  push_cast at hh' hs'
  unfold A D B
  linear_combination hh' - hs'

def law (h : Counts v k)
    (t : ∀ a i u, i ≠ u → (m : ℤ) ∣ mixed (delta i) (delta u) (v.map (question a))) :
    ArrayLaw H (ZMod m) where
  b := β m v
  left u := by unfold β; ring
  right i := by unfold β; ring
  law d i u := by
    by_cases hd : d = 1
    · subst d; simp [β]
    have he : B m v i (d*u) - B m v (d*i) u - B m v i d + B m v (d*i) 1 -
        B m v 1 (d*u) + B m v d u + B m v 1 d - B m v d 1 = 0 := by
      have hx := cross h t i 1 d hd
      have hy := cross h t 1 u d hd
      have hz := cross h t 1 1 d hd
      simp only [mul_one] at hx hy hz
      linear_combination cross h t i u d hd - hx - hy + hz
    unfold β
    linear_combination -he

include hc ht in
lemma diagonal (z : H) (hz : z^2 = 1) (hne : z ≠ 1) :
    β m v z z = (k : ZMod m)^2 - 2*D m v 1 z - 2*B m v 1 z + 2*B m v 1 1 := by
  have h := cross hc ht 1 1 z hne
  have h' := cross hc ht z 1 z hne
  simp only [mul_one, ← pow_two, hz] at h h'
  unfold β
  linear_combination h + h' - swap hc m 1 z (Ne.symm hne)

lemma odd_cast (hk : Odd k) : (k : ZMod 2) = 1 := by
  obtain ⟨u, rfl⟩ := hk
  push_cast
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]

include hc ht in
theorem binary (hk : Odd k) (hm : 2 ∣ m) :
    ∃ b : BinaryLaw H, b.toArrayLaw =
      (law hc ht).reduce (ZMod.castHom hm (ZMod 2)) := by
  let f := ZMod.castHom hm (ZMod 2)
  refine ⟨⟨(law hc ht).reduce f, ?_⟩, rfl⟩
  intro d hd hn
  change f (β m v d d) = 1
  rw [diagonal hc ht d hd hn]
  have hf : f 2 = 0 := by rw [map_ofNat]; decide
  simp [odd_cast hk, hf]

end Normalized
end CayleyGame
