module
public import CommutingLifts.MatroidTestsUpperMap

/-!
# Schur-positive alternating tails and relative comparison with one lost rank
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

universe u

open Equiv Matrix Coordinate Stock Restrictions Cube Cube.Vertex
open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion
open Collisions.Motion.Arrow Collisions.Staircase Collisions.Forest
attribute [local instance high] Collisions.Split.regionEq

namespace Changes

variable {s d n h : ℕ} {I U : Type u} [LinearOrder I] {K : Type*} [Field K]
    {A : Vertex n → Labelled I} (M : Board A K) (c : I → Clr s)
    (S : Slice K s d) (B C : Graphic s d) {T : Groups s n}

open Alternant Polynomial

variable [CharZero K] {M} (Z : M.Labels U) [Fintype U] {m l : ℕ}

include Z

/-- Every upper tail starting at the maximum nullity or later is
Schur positive, including in rank zero. -/
theorem upper_pos (hi : T.Lower B h) (hl : Local M c T)
    (p : ℕ) (hp : n-h ≤ p) (pn : p ≤ n) (m : ℕ) :
    Positive (Fintype.card U) (upper A c B m p) := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · have := T.bound B hi
    have : p = n := by omega
    rw [this, upper, Band.tail_last, Fintype.card_congr (Z.e (final n))]
    exact (B.positivity ((A (final n)).setting c) m).2.2
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨S⟩ := Slice.exists_slice K s hd
  apply of_expanded (upper_expand c B Z m p)
  intro a ha k
  rw [upper_cycles c S B Z hi hl p hp a ha]
  have := Band.finite_close (representation c S B Z k) p
  exact Types.positive _ ha

/-- The right-hand transformation is allowed one extra degree of
horizontal cohomology beyond the starting level of the tail. -/
theorem upper_compare (hw : ∀ J, C.M.IsBase J → B.M.IsBase J)
    (hb : T.Lower B h) (hc : T.Lower C l) (hl : Local M c T)
    (p : ℕ) (hp : n-h ≤ p) (hq : n-l ≤ p+1) (pn : p ≤ n) (m : ℕ) :
    Positive (Fintype.card U) (upper A c B m p - upper A c C m p) := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · have := T.bound B hb
    have : p = n := by omega
    rw [this,upper,upper,Band.tail_last,Band.tail_last,Fintype.card_congr (Z.e (final n))]
    exact B.weak_order ((A (final n)).setting c) C hw m
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨S⟩ := Slice.exists_slice K s hd
  apply of_expanded ((upper_expand c B Z m p).sub (upper_expand c C Z m p))
  intro a ha k
  rw [Cumulative.sub_coeff, Polynomial.coeff_sub]
  exact sub_nonneg.mpr (upper_le c S B C k hw p Z hb hc hl hp hq a ha)

end Changes

namespace Placed


variable {U I : Type u} [Fintype U] [LinearOrder I] {K W : Type*}
    [Field K] [AddCommGroup W] [Module K W]
    {ρ : Perm U →* Module.End K W} {s n d m : ℕ}
    {A : Vertex n → Labelled I} {c : I → Clr s} {T : Groups s n}


variable [CharZero K] (H : Placed A ρ c T) (B C : Graphic s d) {h l : ℕ}

include H

theorem upper_pos (hi : T.Lower B h) (p : ℕ) (hp : n-h ≤ p) (pn : p ≤ n) (m : ℕ) :
    Positive (Fintype.card U) (Changes.upper A c B m p) :=
  Changes.upper_pos c B H.labels hi H.locality p hp pn m

theorem upper_compare (hw : ∀ J, C.M.IsBase J → B.M.IsBase J)
    (hb : T.Lower B h) (hc : T.Lower C l)
    (p : ℕ) (hp : n-h ≤ p) (hq : n-l ≤ p+1) (pn : p ≤ n) (m : ℕ) :
    Positive (Fintype.card U) (Changes.upper A c B m p - Changes.upper A c C m p) :=
  Changes.upper_compare c B C H.labels hw hb hc H.locality p hp hq pn m

theorem compare_one_loss (hw : ∀ J, C.M.IsBase J → B.M.IsBase J)
    (hb : T.Independent B) (hc : T.Lower C (n-1)) (m : ℕ) :
    Positive (Fintype.card U) (Changes.mixed A c B m - Changes.mixed A c C m) := by
  rw [← Changes.upper_zero, ← Changes.upper_zero]
  exact H.upper_compare B C hw ((T.independent_iff B).mp hb) hc 0
    (by omega) (by omega) (by omega) m

end Placed

end MatroidTests

end
end CommutingLifts
