module
public import Splitting.HeadEquation

/-!
# Extraction of the exceptional intertwiner from the residue data
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]

variable (P : System I R) (Q : System J R)

def headPart (X : Matrix I J k) : Matrix I J k := Matrix.of fun i j =>
  if P.h i = Q.h j then X i j else 0

variable [Fintype I] [Fintype J]

lemma down_vanish (π : R →+* k) {X Y : Matrix I J k}
    (hx : Down P Q X) (hy : Down P Q Y) {i : I} {j : J} (h : Q.h j ≤ P.h i) :
    (P.L.map π * Y - X * Q.L.map π) i j = 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h₁ : ∑ m, P.L.map π i m * Y m j = 0 := by
    apply sum_eq_zero
    intro m _
    by_cases hm : P.L i m = 0
    · simp [hm]
    have hh : Y m j = 0 := by
      by_contra hne
      have := hy m j hne
      have := P.strict i m hm
      omega
    rw [hh, mul_zero]
  have h₂ : ∑ m, X i m * Q.L.map π m j = 0 := by
    apply sum_eq_zero
    intro m _
    by_cases hm : Q.L m j = 0
    · simp [hm]
    have hh : X i m = 0 := by
      by_contra hne
      have := hx i m hne
      have := Q.strict m j hm
      omega
    rw [hh, zero_mul]
  rw [h₁,h₂,sub_zero]

/-- A height drop of one sees only the two head matrices. -/
theorem down_head (π : R →+* k) {X Y : Matrix I J k}
    (hx : Down P Q X) (hy : Down P Q Y) {i : I} {j : J} (h : Q.h j = P.h i + 1) :
    (P.L.map π * Y - X * Q.L.map π) i j =
      (P.L.map π * headPart P Q Y - headPart P Q X * Q.L.map π) i j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  congr 1
  · apply sum_congr rfl
    intro m _
    by_cases hm : P.L i m = 0
    · simp [hm]
    have hs := P.strict i m hm
    by_cases hy' : Y m j = 0
    · simp [headPart, hy']
    have := hy m j hy'
    have hh : P.h m = Q.h j := by omega
    simp [headPart, hh]
  · apply sum_congr rfl
    intro m _
    by_cases hm : Q.L m j = 0
    · simp [hm]
    have hs := Q.strict m j hm
    by_cases hx' : X i m = 0
    · simp [headPart, hx']
    have := hx i m hx'
    have hh : P.h i = Q.h m := by omega
    simp [headPart, hh]

variable {P Q} {π : R →+* k} {e : ℕ} {X Y : Matrix I J k}

theorem Graded.head_eq (g : Graded P Q π e X Y) (he : 0 < e) :
    headPart P Q X = headPart P Q Y := by
  ext i j
  simp only [headPart, Matrix.of_apply]
  split
  · rename_i h
    apply sub_eq_zero.mp
    exact (g.compatible i j (by omega)).trans (down_vanish P Q π g.downX g.downY h.ge)
  · rfl

theorem Graded.head (g : Graded P Q π e X Y) (he : 0 < e) :
    Head P Q (headPart P Q X) := by
  intro i j h
  have h' := h
  rw [g.head_eq he] at h'
  simp only [headPart, Matrix.of_apply] at h h'
  split at h
  · rename_i hh
    have hy : Y i j ≠ 0 := by simpa only [hh, ↓reduceIte] using h'
    have h₁ := g.left i j h
    have h₂ := g.right i j hy
    unfold System.left at h₁
    unfold System.right at h₂
    unfold headSlot
    omega
  · contradiction

theorem Graded.head_commutes (g : Graded P Q π e X Y) (he : 2 ≤ e) :
    commutes P Q π (headPart P Q X) := by
  rw [head_equation P Q π _ (g.head (by omega))]
  intro i j h
  obtain ⟨hi,hj,hdrop⟩ := h
  have hx : X i j = 0 := by
    by_contra hn
    have hle := g.left _ _ hn
    unfold System.left at hle
    unfold System.kind at hi hj
    omega
  have hy : Y i j = 0 := by
    by_contra hn
    have hle := g.right _ _ hn
    unfold System.right at hle
    unfold System.kind at hi hj
    omega
  have eq := g.compatible i j (by omega)
  rw [hx,hy,sub_zero, down_head P Q π g.downX g.downY hdrop,
    ← g.head_eq (by omega), Matrix.sub_apply] at eq
  exact sub_eq_zero.mp eq.symm

end Lift

end
end PhasePrices.Splitting
