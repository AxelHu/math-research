module
public import PriceMixed.Box

@[expose] public section

/-!
# The mixed test and its row profiles

This is the passage from the right side of (mixed-test) to (mix-cs).
The affine translation is arbitrary.  An additive equivalence transports
the original product average, while the two increments are held fixed.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {I J R W U V : Type*}

theorem mean_pi {K : Type*} [Field K] [CharZero K]
    [Fintype J] [DecidableEq J] [Fintype W] (f : J → W → K) :
    (𝔼 x : J → W, ∏ j, f j (x j)) = ∏ j, 𝔼 y, f j y := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum f,
    Fintype.card_fun, Nat.cast_pow, prod_const, card_univ]

variable [Fintype W] [AddCommGroup W]

/-- The norm after averaging over one base value. -/
def row (g : W → ℂ) (r t : W) : ℝ := ‖𝔼 y, box g r t y‖

/-- The single-output moment for a uniform pair of shifts. -/
def moment (g : W → ℂ) : ℝ := 𝔼 r, 𝔼 t, row g r t

theorem row_nonneg (g : W → ℂ) (r t : W) : 0 ≤ row g r t := norm_nonneg _

theorem row_le {g : W → ℂ} (hg : Disk g) (r t : W) : row g r t ≤ 1 :=
  ((hg.diff r).diff t).mean

theorem moment_nonneg (g : W → ℂ) : 0 ≤ moment g :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => norm_nonneg _

theorem moment_le {g : W → ℂ} (hg : Disk g) : moment g ≤ 1 :=
  expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => row_le hg _ _

variable [Fintype I] [Fintype J]

omit [Fintype W] [Fintype I] in
theorem box_affine (A : (I → W) ≃+ (J → W)) (b : J → W) (g : J → W → ℂ)
    (u v x : I → W) :
    box (fun w => conj (pack g (A w + b))) u v x =
      conj (∏ j, box (g j) (A u j) (A v j) ((A x + b) j)) := by
  simp only [box, diff, pack, map_add, map_prod, map_mul, starRingEnd_self_apply,
    Pi.add_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [add_right_comm (A x j + A v j) (A u j), add_right_comm (A x j) (A v j),
    add_right_comm (A x j) (A u j)]

variable [DecidableEq I] [DecidableEq J]

/-- The change of variables is on the base $x$ only. -/
theorem box_rows (A : (I → W) ≃+ (J → W)) (b : J → W) (g : J → W → ℂ)
    (u v : I → W) :
    ‖𝔼 x, box (fun w => conj (pack g (A w + b))) u v x‖ =
      ∏ j, row (g j) (A u j) (A v j) := by
  let h := fun j => box (g j) (A u j) (A v j)
  have he : (𝔼 x, ∏ j, h j ((A x + b) j)) = 𝔼 y : J → W, ∏ j, h j (y j) :=
    Fintype.expect_equiv (A.toEquiv.trans (Equiv.addRight b)) _ _ (fun _ => rfl)
  simp_rw [box_affine]
  rw [← mean_conj, he, mean_pi, Complex.norm_conj, norm_prod]
  rfl

/-- Absolute value on the right of (mixed-test). -/
def mixed (A : (I → W) ≃+ (J → W)) (b : J → W)
    (f : I → W → ℂ) (g : J → W → ℂ) : ℝ :=
  ‖𝔼 x, pack f x * conj (pack g (A x + b))‖

variable [AddCommGroup U] [AddCommGroup V] [Fintype U] [Fintype V]

/-- The fourth power estimate (mix-cs), with the product over all rows. -/
theorem mixed_cs (A : (I → W) ≃+ (J → W)) (b : J → W)
    {f : I → W → ℂ} (hf : ∀ i, Disk (f i)) (g : J → W → ℂ)
    {p : U →+ (I → W)} {q : V →+ (I → W)} (hs : Separate p q) :
    mixed A b f g ^ 4 ≤
      𝔼 u, 𝔼 v, ∏ j, row (g j) (A (p u) j) (A (q v) j) := by
  have h := separate_box hs hf (fun x => conj (pack g (A x + b)))
  simpa only [mixed, box_rows] using h

end
end PhasePrices.Mixed
