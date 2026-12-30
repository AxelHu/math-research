module
public import PriceTransfer.Tail

@[expose] public section

/-!
# Hellinger affinities and the two conditional weights

We use square roots of masses throughout. Arbitrary maps to the
label group are allowed. All formulas include fibres of zero mass.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

variable {A B G : Type*} [Fintype A] [Fintype B] [Fintype G]
    [DecidableEq G] [AddCommGroup G]

/-- Square root of the mass pushed to a label by a map. -/
def amplitude (p : A → G) (a : A → ℝ) (z : G) : ℝ :=
  √(∑ x with p x = z, a x ^ 2)

omit [Fintype G] [AddCommGroup G] in
lemma amplitude_nonneg (p : A → G) (a : A → ℝ) (z) : 0 ≤ amplitude p a z :=
  Real.sqrt_nonneg _

omit [Fintype G] [AddCommGroup G] in
lemma amplitude_pos (p : A → G) (a : A → ℝ) (x) (h : a x ≠ 0) :
    0 < amplitude p a (p x) := by
  exact Real.sqrt_pos.2 ((sq_pos_of_ne_zero h).trans_le
    (single_le_sum (f := fun t => a t ^ 2) (fun _ _ => sq_nonneg _)
      (mem_filter.2 ⟨mem_univ x, rfl⟩)))

/-- Shifted Hellinger affinity after applying the projections. -/
def affinity (p : A → G) (q : B → G) (a : A → ℝ) (b : B → ℝ) (v : G) : ℝ :=
  ∑ z, amplitude p a z * amplitude q b (v - z)

lemma affinity_symm (p : A → G) (q : B → G) (a : A → ℝ) (b : B → ℝ) (v : G) :
    affinity q p b a v = affinity p q a b v := by
  unfold affinity
  exact Fintype.sum_equiv (Equiv.subLeft v) _ _ (fun z => by simp [mul_comm])

/-- The weighted squared coefficient on the first side. The formula uses
the field convention for division by zero. -/
def tilted (p : A → G) (q : B → G) (a : A → ℝ) (b : B → ℝ)
    (d : G → ℝ) (v : G) (x : A) : ℝ :=
  a x ^ 2 * (Real.exp (d v) * amplitude q b (v - p x) / amplitude p a (p x))

omit [Fintype G] in
lemma tilted_nonneg (p : A → G) (q : B → G) (a : A → ℝ) (b : B → ℝ)
    (d : G → ℝ) (v : G) (x : A) : 0 ≤ tilted p q a b d v x := by
  unfold tilted
  have := amplitude_nonneg p a (p x)
  have := amplitude_nonneg q b (v - p x)
  positivity

lemma sum_tilted (p : A → G) (q : B → G) (a : A → ℝ) (b : B → ℝ)
    (d : G → ℝ) (v : G) :
    ∑ x, tilted p q a b d v x = Real.exp (d v) * affinity p q a b v := by
  rw [← sum_fiberwise univ p, affinity, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [show ∑ x with p x = z, tilted p q a b d v x =
      (∑ x with p x = z, a x ^ 2) *
        (Real.exp (d v) * amplitude q b (v - z) / amplitude p a z) from by
        rw [sum_mul]
        exact sum_congr rfl fun x hx => by rw [tilted, (mem_filter.mp hx).2]]
  rw [show (∑ x with p x = z, a x ^ 2) = amplitude p a z ^ 2 from
      (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm]
  by_cases hp : amplitude p a z = 0
  · simp [hp]
  field_simp

omit [Fintype G] in
lemma tilted_pair (p : A → G) (q : B → G) (a : A → ℝ) (b : B → ℝ)
    (d : G → ℝ) (x : A) (y : B) {v : G} (hv : v = p x + q y) :
    tilted p q a b d v x * tilted q p b a d v y =
      (Real.exp (d v) * a x * b y) ^ 2 := by
  simp only [tilted, hv, add_sub_cancel_left, add_sub_cancel_right]
  by_cases hx : a x = 0
  · simp [hx]
  by_cases hy : b y = 0
  · simp [hy]
  have hp := (amplitude_pos p a x hx).ne'
  have hq := (amplitude_pos q b y hy).ne'
  field_simp

end
end PhasePrices.Transfer
