module
public import CommutingLifts.MatroidTestsJoint

/-!
# Schur positivity and weak comparison in arbitrary rank on any finite alphabet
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

theorem of_expanded {m r : ℕ} {H : MvPolynomial (Fin m) ℤ[X]}
    (he : Cumulative.Expanded r H)
    (h : ∀ a, Antitone a → ∀ j, 0 ≤ (schurCoeff a H).coeff j) : Positive r H := by
  obtain ⟨p,hp,hs⟩ := Cumulative.positive he h
  simp only [pow_zero, map_one, one_mul] at hp hs
  exact ⟨p,hp,hs⟩

variable [CharZero K] {M} (Z : M.Labels U) [Fintype U]

include Z

/-- With a common labelled comparison board, all transversal choices
independent imply Schur positivity in the original q variable. -/
theorem positive (hi : T.Independent B) (hl : Local M c T) (m : ℕ) :
    Positive (Fintype.card U) (mixed A c B m) := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · have hn : n ≤ 0 := T.bound B ((T.independent_iff B).mp hi)
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rw [Fintype.card_congr (Z.e nil)]
    exact (B.positivity ((A nil).setting c) m).2.2
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨S⟩ := Slice.exists_slice K s hd
  apply of_expanded (expansion c B Z m)
  intro a ha k
  rw [coefficient c S B Z hi hl a ha]
  have := (representation c S B Z k).start_finite
  exact Types.positive _ ha

/-- A rank-preserving weak comparison still holds for the alternating
differences. The independence hypothesis is needed only for C. -/
theorem comparison (hw : ∀ J, C.M.IsBase J → B.M.IsBase J)
    (hi : T.Independent C) (hl : Local M c T) (m : ℕ) :
    Positive (Fintype.card U) (mixed A c B m - mixed A c C m) := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · have hn : n ≤ 0 := T.bound C ((T.independent_iff C).mp hi)
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rw [Fintype.card_congr (Z.e nil)]
    exact B.weak_order ((A nil).setting c) C hw m
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨S⟩ := Slice.exists_slice K s hd
  apply of_expanded ((expansion c B Z m).sub (expansion c C Z m))
  intro a ha k
  rw [Cumulative.sub_coeff, Polynomial.coeff_sub]
  exact sub_nonneg.mpr (coefficient_le c S B C k hw Z hi hl a ha)

end Changes

end MatroidTests

end
end CommutingLifts
