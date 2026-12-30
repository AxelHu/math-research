module

public import NormDual.Arrows

/-! The stable log cost has the same one-shot inequalities and cancels auxiliaries. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

namespace Cost
variable {c : T → T → ℝ}

/-- Natural logarithm of the asymptotic conversion factor. -/
def rate (c : T → T → ℝ) (x y : T) : ℝ :=
  Gauge.regularization (both c) (x,y)

variable (h : Cost S c)
include h

theorem le_initial (x y : T) : rate c x y ≤ c x y :=
  h.arrow_gauge.regularization_le (x,y)

theorem slope (x y : T) (n : ℕ) : n * rate c x y ≤ c (x ^ n) (y ^ n) :=
  h.arrow_gauge.regularization_mem (x,y) n

theorem limit (x y : T) :
    Tendsto (fun n : ℕ => c (x ^ n) (y ^ n) / n) atTop (𝓝 (rate c x y)) :=
  h.arrow_gauge.regularization_tendsto (x,y)

theorem power (x y : T) (n : ℕ) :
    rate c (x ^ n) (y ^ n) = n * rate c x y :=
  h.arrow_gauge.regularization_stable (x,y) n

theorem rate_cost : Cost S (rate c) where
  self x := by
    have a := h.limit x x
    simp only [h.self, zero_div] at a
    exact tendsto_nhds_unique a tendsto_const_nhds
  serial x y z := by
    apply le_of_tendsto_of_tendsto (h.limit x z) ((h.limit x y).add (h.limit y z))
    refine Eventually.of_forall fun n => ?_
    simpa only [add_div] using div_le_div_of_nonneg_right
      (h.serial (x ^ n) (y ^ n) (z ^ n)) (Nat.cast_nonneg (α := ℝ) n)
  parallel x y u v := h.arrow_gauge.regularization_sub (x,y) (u,v)
  mono a x y e := by
    apply h.arrow_gauge.regularization_mono (x := (a,x)) (y := (a,y))
    intro s t
    exact h.mono _ (S.step_mul t e)
  scale r a x := h.arrow_gauge.regularization_scale r (a,x)
  tri a x y z e :=
    h.arrow_gauge.regularization_tri (x := (a,x)) (y := (a,y)) (z := (a,z)) ⟨rfl,rfl,e⟩

theorem parallel_right (x y z : T) : c (x * z) (y * z) ≤ c x y := by
  simpa only [h.self, add_zero] using h.parallel x y z z

theorem reuse (x y z : T) (n : ℕ) :
    c (x ^ n * z) (y ^ n * z) ≤ n * c (x*z) (y*z) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, h.self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have first := h.parallel_right (x*z) (y*z) (x^n)
    have rest := (h.parallel_right (x^n*z) (y^n*z) y).trans ih
    rw [show x * z * x ^ n = x ^ (n+1) * z by rw [pow_succ]; ac_rfl,
        show y * z * x ^ n = x ^ n * z * y by ac_rfl] at first
    rw [show y ^ n * z * y = y ^ (n+1) * z by rw [pow_succ]; ac_rfl] at rest
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((n : ℝ) * _)]
    exact (h.serial _ _ _).trans (add_le_add first rest)

theorem rate_le_catalyst (x y z : T) : rate c x y ≤ c (x*z) (y*z) := by
  apply h.arrow_gauge.regularization_le_of_affine (x := (x,y)) (C := c 1 z + c z 1)
  intro n
  change c (x ^ n) (y ^ n) ≤ _
  linarith only [h.setup (x^n) (y^n) z z, h.reuse x y z n]

theorem cancel (x y z : T) : rate c (x*z) (y*z) = rate c x y := by
  refine le_antisymm (h.rate_cost.parallel_right _ _ _) ?_
  refine Gauge.le_regularization (f := both c) (x := (x*z,y*z)) ?_
  intro n
  change _ ≤ c ((x*z)^n) ((y*z)^n)
  rw [mul_pow, mul_pow, ← h.power]
  exact h.rate_le_catalyst _ _ _

end Cost

end PhasePrices
