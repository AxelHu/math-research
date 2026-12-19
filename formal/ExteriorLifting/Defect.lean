import ExteriorLifting.Series

/-! Lift past the comparison degree before subtracting the two squares.
The coefficient with index n has exterior degree 2n + 2. -/
open ExteriorAlgebra PowerSeries Finset

namespace ExteriorLifting

section Layers
variable {A : Type*} [Ring A] {n : ℕ} {x : PowerSeries A}

theorem coeff_left (y : PowerSeries A) (h : ∀ i < n, coeff i x = 0) :
    coeff n (x*y) = coeff n x * coeff 0 y := by
  rw [coeff_mul, sum_eq_single (n, 0)]
  · rintro ⟨i, j⟩ hij hn
    rw [mem_antidiagonal] at hij
    dsimp only at hij ⊢
    have hi : i < n := by
      by_contra! hi
      exact hn (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [h i hi, zero_mul]
  · exact fun hn => (hn (mem_antidiagonal.mpr (Nat.add_zero _))).elim

theorem coeff_right (y : PowerSeries A) (h : ∀ i < n, coeff i x = 0) :
    coeff n (y*x) = coeff 0 y * coeff n x := by
  rw [coeff_mul, sum_eq_single (0, n)]
  · rintro ⟨i, j⟩ hij hn
    rw [mem_antidiagonal] at hij
    dsimp only at hij ⊢
    have hj : j < n := by
      by_contra! hj
      exact hn (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [h j hj, mul_zero]
  · exact fun hn => (hn (mem_antidiagonal.mpr (Nat.zero_add _))).elim

theorem first_difference {y : PowerSeries A} (xx : x*x = 0) (yy : y*y = 0)
    (e : ∀ i < n, coeff i x = coeff i y) :
    coeff 0 x * coeff n (x-y) + coeff n (x-y) * coeff 0 y = 0 := by
  have he : ∀ i < n, coeff i (x-y) = 0 :=
    fun i hi => by rw [map_sub, e _ hi, sub_self]
  rw [← coeff_right x he, ← coeff_left y he, ← map_add]
  rw [mul_sub, sub_mul, xx, yy, sub_zero, sub_add_cancel, map_zero]

end Layers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

structure Product (B : Rows R M) (w : Series R M) : Prop where
  degree : GradedSeries 2 w
  start : coeff 0 w = B.F * B.G
  square : w * w = 0

namespace Product

variable {B : Rows R M} {w x y u : Series R M} {n : ℕ}

theorem of_odd (half : ∃ b : R, b + b = 1)
    (h : GradedSeries 1 x) (k : GradedSeries 1 y)
    (hx : coeff 0 x = B.F) (hy : coeff 0 y = B.G) :
    Product B (x*y) := by
  refine ⟨h.mul k, ?_, h.product_zero k half⟩
  rw [coeff_left y (by intro i hi; omega), hx, hy]

theorem transport (W : Product B w) (hu : GradedSeries 0 u) (h : coeff 0 u = 1) :
    Product B (u*w) := by
  refine ⟨hu.mul W.degree, ?_, ?_⟩
  · rw [coeff_left w (by intro i hi; omega), h, one_mul, W.start]
  · rw [mul_assoc, ← mul_assoc w u w, W.degree.central (by decide) u,
      mul_assoc u w w, W.square, mul_zero, mul_zero]

theorem defect (X : Product B x) (Y : Product B y) (half : ∃ b : R, b + b = 1)
    (eq : ∀ i < n, coeff i x = coeff i y) :
    B.F * B.G * coeff n (x-y) = 0 := by
  have h := first_difference X.square Y.square eq
  have hc := even_central (n := 2*0+2) (by decide) (X.degree 0) (coeff n (x-y))
  rw [X.start] at hc
  rw [X.start, Y.start, ← hc] at h
  exact cancel_double half h

theorem correction (X : Product B x) (Y : Product B y) (half : ∃ b : R, b + b = 1)
    (eq : ∀ i < n, coeff i x = coeff i y) :
    ∃ p ∈ part R M (2*n + 1), ∃ q ∈ part R M (2*n + 1),
      coeff n (x-y) = p * B.G + B.F * q := by
  refine ((B.variation_exact n).1 _ ?_).mp (X.defect Y half eq)
  rw [map_sub]
  exact Submodule.sub_mem _ (X.degree n) (Y.degree n)

end Product
end ExteriorLifting
