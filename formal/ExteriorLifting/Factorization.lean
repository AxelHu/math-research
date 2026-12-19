import ExteriorLifting.Lift

/-! Factorization in all degrees, with no bound on the dimension.
The recursion at order n does not change any earlier coefficient. -/
open ExteriorAlgebra PowerSeries

namespace ExteriorLifting.Approximation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {B : Rows R M} {w : Series R M}

theorem odd_constant (x : M) : GradedSeries 1 (C (ι R x)) := by
  intro i
  rw [coeff_C]
  split
  · subst i
    change ι R x ∈ part R M 1
    rw [part, exteriorPower, pow_one]
    exact LinearMap.mem_range_self _ _
  exact Submodule.zero_mem _

noncomputable def initial (hw : Product B w) : Approximation B w 0 where
  x := C B.F
  y := C B.G
  xodd := odd_constant B.f
  yodd := odd_constant B.g
  xzero := by rw [coeff_C, if_pos rfl]
  yzero := by rw [coeff_C, if_pos rfl]
  agreement i hi := by
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    rw [hw.start, ← map_mul PowerSeries.C B.F B.G, coeff_C, if_pos rfl]

variable (half : ∃ b : R, b + b = 1) (hw : Product B w)

noncomputable def tower : ∀ n, Approximation B w n
  | 0 => initial hw
  | n+1 => (extend half hw (tower n)).choose

theorem stable (i n : ℕ) (hi : i ≤ n) :
    coeff i (tower half hw n).x = coeff i (tower half hw i).x ∧
    coeff i (tower half hw n).y = coeff i (tower half hw i).y := by
  induction n, hi using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ n hn ih =>
    have e := (extend half hw (tower half hw n)).choose_spec i hn
    rw [tower]
    exact ⟨e.1.trans ih.1, e.2.trans ih.2⟩

include half hw in
/-- In the completed graded algebra, having square zero is also sufficient. -/
theorem factorization :
    ∃ x y : Series R M, GradedSeries 1 x ∧ GradedSeries 1 y ∧
      coeff 0 x = B.F ∧ coeff 0 y = B.G ∧ w = x*y := by
  let a := tower half hw
  let x := PowerSeries.mk (fun i => coeff i (a i).x)
  let y := PowerSeries.mk (fun i => coeff i (a i).y)
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show coeff i x = _ from coeff_mk _ _]
    exact (a i).xodd i
  · intro i
    rw [show coeff i y = _ from coeff_mk _ _]
    exact (a i).yodd i
  · rw [show coeff 0 x = _ from coeff_mk _ _]
    exact (a 0).xzero
  · rw [show coeff 0 y = _ from coeff_mk _ _]
    exact (a 0).yzero
  apply PowerSeries.ext
  intro n
  rw [(a n).agreement n le_rfl]
  apply congr_product
  · intro i hi
    rw [show coeff i x = _ from coeff_mk _ _]
    exact (stable half hw i n hi).1
  intro i hi
  rw [show coeff i y = _ from coeff_mk _ _]
  exact (stable half hw i n hi).2

end ExteriorLifting.Approximation
