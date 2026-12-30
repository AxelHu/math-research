module

public import PhaseNorms.Projections
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp

/-! The price of a shared label is proportional to the logarithm of its dimension. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

/-- Compare powers with dimensions differing by a bounded factor. -/
theorem bounded_rounding {a b x y : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ n k : ℕ, |n * y - k * x| ≤ |n * b - k * a|) :
    y = b * (x / a) := by
  have bound (n : ℕ) : n * |y - b * (x / a)| ≤ a * (1 + |x / a|) := by
    let k := ⌊(n : ℝ) * b / a⌋₊
    have h₁ : k * a ≤ n * b := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
    have h₂ : n * b < (k + 1 : ℝ) * a :=
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    have e : |n * b - k * a| ≤ a := by
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul]
    have eq : (n : ℝ) * (y - b * (x / a)) =
        (n * y - k * x) - (n * b - k * a) * (x / a) := by
      field_simp
      ring
    rw [eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, mul_add, mul_one]
    exact add_le_add ((h n k).trans e) (mul_le_mul_of_nonneg_right e (abs_nonneg _))
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply Gauge.compare_slopes (C := a * (1 + |x / a|))
  intro n
  simpa only [mul_zero,add_zero] using bound n

variable {M : Submonoid T} {L : M → T → ℝ}

/-- Each label is indexed by its support and an arbitrary dimension index.
    The only comparison input is padding and truncation along powers. -/
structure LabelData (S : Model T) (M : Submonoid T) (I D : Type*)
    (γ : Finset I → D → M) (w : D → ℝ) : Prop where
  nonneg (j : D) : 0 ≤ w j
  positive : ∃ j : D, 0 < w j
  compare (A : Finset I) : 2 ≤ A.card → ∀ (i j : D) (n k : ℕ),
    logRate S (↑(γ A i) ^ n) (↑(γ A j) ^ k) ≤ |n * w i - k * w j|

variable {I D : Type*} {γ : Finset I → D → M} {w : D → ℝ}

theorem LabelData.slopes (h : LabelData S M I D γ w) {f : M → ℝ}
    (hf : NormWires.Admissible (fun x y : M => logRate S x y) f) :
    ∃ a : Finset I → ℝ, (∀ A, 2 ≤ A.card → |a A| ≤ 1) ∧
      ∀ A, 2 ≤ A.card → ∀ j, f (γ A j) = w j * a A := by
  obtain ⟨i,hi⟩ := h.positive
  have law (A : Finset I) (ha : 2 ≤ A.card) (j : D) (n k : ℕ) :
      |n * f (γ A j) - k * f (γ A i)| ≤ |n * w j - k * w i| := by
    have p : Stable f := AdditivePrice.stable hf.mul
    rw [← p, ← p]
    exact (hf.lip _ _).trans (h.compare A ha j i n k)
  refine ⟨fun A => f (γ A i) / w i, ?_, ?_⟩
  · intro A ha
    rw [abs_div, abs_of_pos hi, div_le_iff₀ hi, one_mul]
    simpa [abs_of_pos hi] using law A ha i 1 0
  · intro A ha j
    exact bounded_rounding hi (h.nonneg j) (law A ha j)

end PhasePrices
