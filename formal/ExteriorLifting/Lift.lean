import ExteriorLifting.Defect

/-! A square-zero product with split initial rows lifts one degree at a time. -/
open ExteriorAlgebra PowerSeries Finset

namespace ExteriorLifting

section Ring
variable {A : Type*} [Ring A] {n : ℕ} {x y f g : PowerSeries A}

theorem congr_product (hx : ∀ i ≤ n, coeff i x = coeff i f)
    (hy : ∀ i ≤ n, coeff i y = coeff i g) :
    coeff n (x*y) = coeff n (f*g) := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have h := mem_antidiagonal.mp hp
  rw [hx p.1 (by omega), hy p.2 (by omega)]

theorem unchanged (x : PowerSeries A) (p : A) {i : ℕ} (hi : i < n) :
    coeff i (x + monomial n p) = coeff i x := by
  rw [map_add, coeff_monomial, if_neg hi.ne, add_zero]

theorem change_product (x y : PowerSeries A) (p q : A) (hn : 0 < n) :
    coeff n ((x + monomial n p) * (y + monomial n q)) =
      coeff n (x*y) + (p * coeff 0 y + coeff 0 x * q) := by
  have early (a : A) : ∀ i < n, coeff i (monomial n a) = 0 :=
    fun i hi => by rw [coeff_monomial, if_neg hi.ne]
  rw [add_mul, mul_add x, map_add, map_add, coeff_right x (early q),
    coeff_left _ (early p), unchanged y q hn, coeff_monomial_same,
    coeff_monomial_same, add_assoc, add_comm (coeff 0 x * q)]

end Ring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {B : Rows R M} {w : Series R M} {n : ℕ}

theorem add_term {a : ℕ} {x : Series R M} (hx : GradedSeries a x)
    {p : ExteriorAlgebra R M} (hp : p ∈ part R M (2*n + a)) :
    GradedSeries a (x + monomial n p) := by
  intro i
  rw [map_add, coeff_monomial]
  refine Submodule.add_mem _ (hx i) ?_
  split
  · subst i
    exact hp
  exact Submodule.zero_mem _

/-- The coefficient at the indicated order is included. -/
structure Approximation (B : Rows R M) (w : Series R M) (n : ℕ) where
  x : Series R M
  y : Series R M
  xodd : GradedSeries 1 x
  yodd : GradedSeries 1 y
  xzero : coeff 0 x = B.F
  yzero : coeff 0 y = B.G
  agreement : ∀ i ≤ n, coeff i w = coeff i (x*y)

namespace Approximation

theorem extend (half : ∃ b : R, b + b = 1) (hw : Product B w) (a : Approximation B w n) :
    ∃ b : Approximation B w (n+1), ∀ i ≤ n,
      coeff i b.x = coeff i a.x ∧ coeff i b.y = coeff i a.y := by
  have ha := Product.of_odd half a.xodd a.yodd a.xzero a.yzero
  obtain ⟨p, hp, q, hq, e⟩ := hw.correction (n := n+1) ha half
    (fun i hi => a.agreement i (Nat.le_of_lt_succ hi))
  refine ⟨⟨_, _, add_term a.xodd hp, add_term a.yodd hq, ?_, ?_, ?_⟩, ?_⟩
  · rw [unchanged a.x p (Nat.succ_pos n), a.xzero]
  · rw [unchanged a.y q (Nat.succ_pos n), a.yzero]
  · intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · rw [change_product _ _ _ _ (Nat.succ_pos n), a.xzero, a.yzero, ← e, map_sub,
        add_comm (coeff _ (a.x * a.y)), sub_add_cancel]
    · rw [a.agreement i (by omega)]
      apply congr_product
      · exact fun j hj => (unchanged _ _ (by omega)).symm
      exact fun j hj => (unchanged _ _ (by omega)).symm
  intro i hi
  exact ⟨unchanged _ _ (by omega), unchanged _ _ (by omega)⟩

end Approximation
end ExteriorLifting
