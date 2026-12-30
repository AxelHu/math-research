module
public import CommutingLifts.DoubleMarkOuterPair
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ideal membership for every two-rowed minor times the last corner
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace Annihilator
open PowerBridge.Corner

variable {R : Type*} [CommRing R] {I : Type*}

def minors (P : Matrix I I R) : Ideal R :=
  Ideal.span (Set.range (fun s : (I × I) × (I × I) =>
    P s.1.1 s.2.1 * P s.1.2 s.2.2 - P s.1.1 s.2.2 * P s.1.2 s.2.1))

variable [Fintype I]

def sides (P : Matrix I I R) (u v : I → R) : Ideal R :=
  Ideal.span (Set.range (row P u)) ⊔ Ideal.span (Set.range (col P v))

theorem map_row {S : Type*} [CommRing S] (q : R →+* S) (P : Matrix I I R) (u : I → R) (j : I) :
    row (P.map q) (q ∘ u) j = q (row P u j) := by
  simp only [row, Matrix.map_apply, Function.comp_apply, map_sum, map_mul]

theorem map_col {S : Type*} [CommRing S] (q : R →+* S) (P : Matrix I I R) (v : I → R) (i : I) :
    col (P.map q) (q ∘ v) i = q (col P v i) := by
  simp only [col, Matrix.map_apply, Function.comp_apply, map_sum, map_mul]

theorem map_phi {S : Type*} [CommRing S] (q : R →+* S) (P : Matrix I I R) (u v : I → R) :
    phi (P.map q) (q ∘ u) (q ∘ v) = q (phi P u v) := by
  simp only [phi, map_row, Function.comp_apply, map_sum, map_mul]

variable [LinearOrder I]

theorem minors_le (Y : Matrix I I R) (u v : I → R) (r : ℕ)
    (hy : ∀ i j, j ≤ i → Y i j = 0) (hn : Y^(r+2) = 0)
    (hs : Fintype.card I ≤ 2*(r+2)) :
    minors (Y^(r+1)) ≤ kill (sides (Y^(r+1)) u v) (phi (Y^r) u v) := by
  let J := sides (Y^(r+1)) u v
  let q := Ideal.Quotient.mk J
  have hy' : ∀ i j, j ≤ i → (Y.map q) i j = 0 := by
    intro i j h
    rw [Matrix.map_apply, hy i j h, map_zero]
  have hn' : (Y.map q)^(r+2) = 0 := by
    rw [← Matrix.map_pow, hn, Matrix.map_zero _ (map_zero q)]
  have hu : ∀ j, row ((Y.map q)^(r+1)) (q ∘ u) j = 0 := by
    intro j
    rw [← Matrix.map_pow, map_row]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_range_self j)))
  have hv : ∀ i, col ((Y.map q)^(r+1)) (q ∘ v) i = 0 := by
    intro i
    rw [← Matrix.map_pow, map_col]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)))
  rw [minors, Ideal.span_le]
  rintro _ ⟨⟨⟨i, k⟩, j, l⟩, rfl⟩
  have h := OuterPair.product_zero _ _ _ r hy' hn' hs hu hv i k j l
  rw [← Matrix.map_pow, ← Matrix.map_pow, map_phi] at h
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  simpa only [map_mul, map_sub, Matrix.map_apply] using h

/-- The reverse ideal inclusion only needs regularity after imposing the minors. -/
theorem equality (Y : Matrix I I R) (u v : I → R) (r : ℕ)
    (hy : ∀ i j, j ≤ i → Y i j = 0) (hn : Y^(r+2) = 0)
    (hs : Fintype.card I ≤ 2*(r+2))
    (reg : ∀ x, x * phi (Y^r) u v ∈ sides (Y^(r+1)) u v ⊔ minors (Y^(r+1)) →
      x ∈ sides (Y^(r+1)) u v ⊔ minors (Y^(r+1))) :
    kill (sides (Y^(r+1)) u v) (phi (Y^r) u v) =
      sides (Y^(r+1)) u v ⊔ minors (Y^(r+1)) := by
  apply le_antisymm
  · intro x hx
    exact reg x (Ideal.mem_sup_left hx)
  · exact sup_le (fun x hx => Ideal.mul_mem_right _ _ hx) (minors_le Y u v r hy hn hs)

end Annihilator

end DoubleMark

end
end CommutingLifts
