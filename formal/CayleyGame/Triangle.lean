import CayleyGame.Fold
import Mathlib.Data.ZMod.Basic

/-!
# Independent adjustments of all pairs away from a base letter

The alternating block x b y x b y has zero signed counts. Away
from b its only mixed changes are +1 at (x,y) and -1 at (y,x).
Thus the swap identity suffices to realize any array of based
counts, also over Z via ZMod 0.
-/

namespace CayleyGame

variable {X : Type*}

lemma triangle (b x y : X) (n : ℕ) :
    ∃ v : List X, Even v.length ∧ (∀ f, alternating f v = 0) ∧
      ∀ f g, (∀ z, f z * g z = 0) → f b = 0 → g b = 0 →
        mixed f g v = n * (f x * g y - f y * g x) := by
  induction n with
  | zero =>
    refine ⟨[], ⟨0, rfl⟩, fun _ => rfl, fun f g _ _ _ => ?_⟩
    simp [mixed]
  | succ n ih =>
    obtain ⟨v, hv, ha, hm⟩ := ih
    refine ⟨v ++ [x, b, y, x, b, y], ?_, ?_, ?_⟩
    · rw [List.length_append]
      exact hv.add ⟨3, rfl⟩
    · intro f
      rw [alternating_append, ha]
      simp only [alternating]
      ring
    intro f g hd hf hg
    rw [mixed_append, ha, hm f g hd hf hg, Nat.cast_succ]
    simp only [mixed, alternating, hf, hg]
    linear_combination -hd x - hd y

lemma adjust (b x y : X) (k : ℤ) (w : List X) (hw : Even w.length) :
    ∃ v : List X, Even v.length ∧ (∀ f, alternating f v = alternating f w) ∧
      ∀ f g, (∀ z, f z * g z = 0) → f b = 0 → g b = 0 →
        mixed f g v = mixed f g w + k * (f x * g y - f y * g x) := by
  rcases le_total 0 k with hk | hk
  · obtain ⟨v, hv, ha, hm⟩ := triangle b x y k.natAbs
    refine ⟨w ++ v, by rw [List.length_append]; exact hw.add hv, ?_, ?_⟩
    · intro f
      rw [alternating_append, ha, mul_zero, add_zero]
    intro f g hd hf hg
    rw [mixed_append, hm f g hd hf hg, ha, Int.natCast_natAbs, abs_of_nonneg hk]
    ring
  · obtain ⟨v, hv, ha, hm⟩ := triangle b y x k.natAbs
    refine ⟨w ++ v, by rw [List.length_append]; exact hw.add hv, ?_, ?_⟩
    · intro f
      rw [alternating_append, ha, mul_zero, add_zero]
    intro f g hd hf hg
    rw [mixed_append, hm f g hd hf hg, ha, Int.natCast_natAbs, abs_of_nonpos hk]
    ring

variable [DecidableEq X] {m : ℕ}

lemma realize_on (b : X) (w : List X) (hw : Even w.length)
    (A : X → X → ZMod m) (hs : ∀ x y, x ≠ y → A x y + A y x =
      (alternating (delta x) w : ZMod m) * (alternating (delta y) w : ZMod m))
    (s : Finset (X × X)) :
    ∃ v : List X, Even v.length ∧ (∀ f, alternating f v = alternating f w) ∧
      ∀ x y, (x,y) ∈ s → x ≠ y → x ≠ b → y ≠ b →
        (mixed (delta x) (delta y) v : ZMod m) = A x y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w, hw, fun _ => rfl, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨v, hv, ha, hm⟩ := ih
    by_cases h : x = y ∨ x = b ∨ y = b
    · refine ⟨v, hv, ha, fun i j hij ne ni nj => ?_⟩
      rcases Finset.mem_insert.mp hij with he | he
      · cases he
        tauto
      exact hm i j he ne ni nj
    push Not at h
    obtain ⟨ne, nx, ny⟩ := h
    by_cases hr : (y,x) ∈ s
    · refine ⟨v, hv, ha, fun i j hij ne' ni nj => ?_⟩
      rcases Finset.mem_insert.mp hij with he | he
      · cases he
        apply add_right_cancel (b := A y x)
        conv_rhs => rw [hs x y ne]
        rw [← hm y x hr ne.symm ny nx, ← Int.cast_add, mixed_swap _ _ (delta_disjoint ne),
          ha, ha, Int.cast_mul]
      exact hm i j he ne' ni nj
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (A x y - (mixed (delta x) (delta y) v : ZMod m))
    obtain ⟨u, hu, he, hq⟩ := adjust b x y k v hv
    refine ⟨u, hu, fun f => (he f).trans (ha f), fun i j hij ne' ni nj => ?_⟩
    rw [hq _ _ (delta_disjoint ne') (by simp [delta, ni.symm]) (by simp [delta, nj.symm])]
    rcases Finset.mem_insert.mp hij with h' | h'
    · cases h'
      simp [delta, ne, hk]
    have hx : delta i x * delta j y = 0 := by
      by_cases e : x = i
      · subst i
        have hne : y ≠ j := fun h => hp (h.symm ▸ h')
        simp [delta, hne]
      simp [delta, e]
    have hy : delta i y * delta j x = 0 := by
      by_cases e : y = i
      · subst i
        have hne : x ≠ j := fun h => hr (h.symm ▸ h')
        simp [delta, hne]
      simp [delta, e]
    rw [hx, hy, sub_zero, mul_zero, add_zero, hm i j h' ne' ni nj]

end CayleyGame
