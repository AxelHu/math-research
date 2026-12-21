import CayleyGame.Based
import CayleyGame.Triangle
import CayleyGame.Residues

/-!
# A sufficient system of pair equations

The base clause E 1 maps to 1 at every player. Realize the entries
on the other clauses, test the other questions, then restore 1.
This constructs a word with exactly the stated multiplicity k.
-/

namespace CayleyGame

open Row

variable {H : Type*} [Group H] {m : ℕ} {k : ℤ}

structure ResidueSystem (H : Type*) [Group H] (m : ℕ) (k : ℤ) where
  A : H → H → ZMod m
  D : H → H → ZMod m
  B : H → H → ZMod m
  even_swap : ∀ i j, i ≠ j → A i j + A j i = (k : ZMod m)^2
  odd_swap : ∀ i j, i ≠ j → D i j + D j i = (k : ZMod m)^2
  cross : ∀ i u d, d ≠ 1 →
    A i (d*i) + D u (d*u) + B i (d*u) - B (d*i) u = (k : ZMod m)^2

namespace ResidueSystem

variable (S : ResidueSystem H m k)

def array : Row H → Row H → ZMod m
  | E i, E j => S.A i j
  | O u, O v => S.D u v
  | E i, O u => S.B i u
  | O u, E i => -(k : ZMod m)^2 - S.B i u

variable [DecidableEq H]

lemma swap {w : List (Row H)} (hc : Counts w k) (x y : Row H) (hne : x ≠ y) :
    S.array x y + S.array y x =
      (alternating (delta x) w : ZMod m) * (alternating (delta y) w : ZMod m) := by
  cases x <;> cases y <;> simp only [array, hc.1, hc.2, Int.cast_neg]
  · rw [S.even_swap _ _ (by simpa using hne), pow_two]
  · ring
  · ring
  · rw [S.odd_swap _ _ (by simpa using hne)]
    ring

lemma project {v : List (Row H)}
    (hm : ∀ x y, x ≠ y → x ≠ E 1 → y ≠ E 1 →
      (mixed (delta x) (delta y) v : ZMod m) = S.array x y)
    (a i j : H) (hi : i ≠ 1) (hj : j ≠ 1) (hne : i ≠ j) :
    (m : ℤ) ∣ mixed (delta i) (delta j) (v.map (question a)) := by
  let u := i*a⁻¹
  let d := j*i⁻¹
  have hd : d*i = j := inv_mul_cancel_right j i
  have hdi : d ≠ 1 := by
    intro he
    rw [he, one_mul] at hd
    exact hne hd
  have hu : u*a = i := inv_mul_cancel_right i a
  have hdu : d*u*a = j := by rw [mul_assoc, hu, hd]
  have hne' : u ≠ d*u := by simpa [eq_comm] using hdi
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ m, mixed_map, split_question hu,
    split_question hdu, mixed_add_left, mixed_add_right, mixed_add_right]
  push_cast
  rw [hm (E i) (E j) (by simp [hne]) (by simp [hi]) (by simp [hj]),
    hm (E i) (O (d*u)) (by simp) (by simp [hi]) (by simp),
    hm (O u) (E j) (by simp) (by simp) (by simp [hj]),
    hm (O u) (O (d*u)) (by simp [hne']) (by simp) (by simp)]
  simp only [array, ← hd]
  linear_combination S.cross i u d hdi

include S in
theorem realizes [Fintype H] : PassesMod H m k := by
  letI : Fintype (Row H) := Fintype.ofFinite _
  obtain ⟨w, hw, hc⟩ := integer_word (H := H) k
  obtain ⟨v, hv, ha, hm⟩ := realize_on (E 1) w hw S.array (S.swap hc.counts) Finset.univ
  have hc' : Weight v k := fun f => (ha f).trans (hc f)
  refine ⟨v, hv, hc'.counts, fun a => restore_anchor 1 (fun t => hc'.balanced a _) ?_⟩
  exact S.project (fun x y => hm x y (Finset.mem_univ _)) a

end ResidueSystem
end CayleyGame
