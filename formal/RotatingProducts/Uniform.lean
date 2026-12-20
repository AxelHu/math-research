import RotatingProducts.Quotient

/-! A scale-free version. A witness can be tested against any nonzero
coordinate, in particular one of maximal norm. -/

noncomputable section

namespace RotatingProducts

open Finset

variable {n : ℕ} {𝕜 : Type*} [NormedField 𝕜] {C : ℝ} {X Y : Chart 𝕜 n}

def coeff {k : ℕ} (v : Exterior 𝕜 n k) (A : Square 𝕜 n) (I : Row n (k + 1)) : 𝕜 :=
  v fun t => A (I t)

/-- The inverse exterior test relative to the scale of one coordinate. -/
def Chart.RelativeTest (X : Chart 𝕜 n) (C : ℝ) (k : Fin n) (v : Exterior 𝕜 n k.val)
    (m : 𝕜) : Prop :=
  ∀ I, ‖coeff v X.inverse I‖ * X.mass (k.val + 1) ≤ C * ‖m‖

theorem Chart.RelativeTest.normalize {k : Fin n} {v : Exterior 𝕜 n k.val} {m : 𝕜}
    (h : Chart.RelativeTest X C k v m) (hm : m ≠ 0) :
    X.InverseTest C k (m⁻¹ • v) := by
  intro i I
  let J : Row n (k.val + 1) := Fin.cons i I
  change ‖m⁻¹ * coeff v X.inverse J‖ * _ ≤ _
  rw [norm_mul, norm_inv, ← div_eq_inv_mul, div_mul_eq_mul_div,
      div_le_iff₀ (norm_pos_iff.mpr hm)]
  exact h _

/-- The output vector may be supplied without fixing any normalization. -/
def RelativeOutputs (X Y : Chart 𝕜 n) (C : ℝ) : Prop :=
  ∀ k, (∃ j, k < j) → Gap X.scale C k →
    ∃ (v : Exterior 𝕜 n k.val) (I : Row n (k.val + 1)), coeff v 1 I ≠ 0 ∧
      X.RelativeTest C k v (coeff v 1 I) ∧ Y.RelativeTest C k v (coeff v 1 I)

theorem RelativeOutputs.normalize (h : RelativeOutputs X Y C) :
    CommonOutputs X Y C := by
  intro k hk hg
  obtain ⟨v, I, hi, hx, hy⟩ := h k hk hg
  let m := coeff v 1 I
  refine ⟨m⁻¹ • v, ?_, hx.normalize hi, hy.normalize hi⟩
  refine ⟨I 0, Fin.tail I, ?_⟩
  unfold exteriorEntry
  rw [Fin.cons_self_tail]
  change 1 ≤ ‖m⁻¹ * m‖
  rw [inv_mul_cancel₀ hi, norm_one]

/-- A single positive constant works for all factorizations and
all systems of exterior outputs at the given dimension and bounds. -/
theorem uniform_quotient (n : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {𝕜 : Type*} [NormedField 𝕜] (X Y : Chart 𝕜 n),
      X.Bounded C → Y.Bounded C → Comparable X Y C → RelativeOutputs X Y C →
        BoundedEntries (Y.inverse * X.matrix) D := by
  refine ⟨max 1 (quotientCost n C), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro 𝕜 inst X Y hx hy comp out i j
  exact (quotient hc hx hy comp out.normalize i j).trans (le_max_right ..)

end RotatingProducts
