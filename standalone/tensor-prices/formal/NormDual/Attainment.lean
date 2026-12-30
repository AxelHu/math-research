module

public import NormDual.Rate

/-! An extremal logarithmic price for each input and output. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

namespace Cost
variable {c : T → T → ℝ}

/-- Compare n input blocks with n output blocks and one test object. -/
def test (c : T → T → ℝ) (x y : T) (n : ℕ) (u : T) : ℝ :=
  rate c (x ^ n) (y ^ n * u) - n * rate c x y

variable (h : Cost S c)
include h

theorem test_blocks (x y : T) : Blocks S (test c x y) where
  norm n := by
    constructor
    · simp [test, h.power]
    · intro u v e
      exact sub_le_sub (h.rate_cost.mono _ (S.step_mul (y ^ n) e)) le_rfl
    · intro r u
      unfold test
      rw [← S.scale_mul, h.rate_cost.scale]
      ring
    · intro u v w e
      simp only [test, exp_sub, ← add_div]
      exact div_le_div_of_nonneg_right (h.rate_cost.tri _ (S.sum_mul (y ^ n) e)) (exp_pos _).le
  pair i j u v := by
    unfold test
    rw [pow_add, pow_add, mul_mul_mul_comm, Nat.cast_add]
    linarith [h.rate_cost.parallel (x ^ i) (y ^ i * u) (x ^ j) (y ^ j * v)]
  power i k u := by
    unfold test
    rw [pow_mul, pow_mul, ← mul_pow, h.power, Nat.cast_mul]
    ring

theorem test_step (x y u : T) (n : ℕ) :
    test c x y n (u * y) = rate c x y + test c x y (n+1) (u * x) := by
  unfold test
  rw [pow_succ x, pow_succ y, ← mul_assoc _ u x, h.cancel, Nat.cast_succ,
      show y ^ n * (u * y) = y ^ n * y * u by ac_rfl]
  ring

theorem test_support (x y : T) :
    Supports x y (rate c x y) (Blocks.envelope (test c x y)) := by
  intro t
  have b := h.test_blocks x y
  have cofinal : Tendsto (fun i : ℕ => i + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  apply tendsto_nhds_unique (b.tendsto _)
  exact (((b.tendsto (t*x)).comp cofinal).const_add (rate c x y)).congr
    (fun n => (h.test_step x y t n).symm)

theorem attainment (x y : T) :
    ∃ f, Price S f ∧ f y - f x = rate c x y := by
  have b := h.test_blocks x y
  obtain ⟨f, -, hf, he⟩ := support_price b.gauge b.stable (h.test_support x y)
  exact ⟨f, hf, he⟩

theorem duality (he : ∀ f, Price S f → ∀ a b, f b - f a ≤ c a b) (x y : T) :
    IsGreatest {r | ∃ f, Price S f ∧ f y - f x = r} (rate c x y) := by
  refine ⟨h.attainment x y, ?_⟩
  rintro r ⟨f,hf,rfl⟩
  refine Gauge.le_regularization (f := both c) (x := (x,y)) ?_
  intro n
  change _ ≤ c (x ^ n) (y ^ n)
  rw [mul_sub, ← hf.mul.stable, ← hf.mul.stable]
  exact he f hf _ _

end Cost

end PhasePrices
