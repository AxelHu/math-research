import EntropySubgroups.Profile.Minimum

/-!
# Exact entropy constraints

For a fixed second law, compare each of its translates with the current
output law. At least one translate in the mixture has cross entropy at most
the output entropy. Moving the first input towards that point mass cannot
increase the output entropy, and realizes every smaller input entropy.
-/

noncomputable section

open Finset Real
open EntropySubgroups.Section

namespace EntropySubgroups.Profile

variable {G : Type*} [Fintype G]

/-- The cross-entropy comparison is only valid on the support of the
reference law. In particular we never take a log ratio at a zero atom. -/
private theorem cross_bound {P Q : G → ℝ} (hp : IsLaw P) (hq : IsLaw Q)
    (hs : ∀ z, P z = 0 → Q z = 0) :
    H Q ≤ ∑ z, Q z * (-log (P z)) := by
  calc
    H Q ≤ ∑ z, (Q z * (-log (P z)) + (P z - Q z)) := by
      refine sum_le_sum fun z _ => ?_
      rcases (hq.1 z).eq_or_lt with hz | hz
      · simpa only [← hz, zero_mul, sub_zero, zero_add] using hp.1 z
      have hP : 0 < P z := (hp.1 z).lt_of_ne (fun he => hz.ne' (hs z he.symm))
      have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hP hz)) hz.le
      rw [log_div hP.ne' hz.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hz.ne', mul_one] at h
      linarith only [h]
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hp.2, hq.2, sub_self, add_zero]

variable [AddCommGroup G]

private def cost (Y P : G → ℝ) (a : G) : ℝ :=
  ∑ z, Y (z - a) * (-log (P z))

private theorem average_cost (X Y P : G → ℝ) :
    ∑ z, conv X Y z * (-log (P z)) = ∑ a, X a * cost Y P a := by
  simp only [conv, cost, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem good_shift {X : G → ℝ} (hx : IsLaw X) (Y : G → ℝ) :
    ∃ a, 0 < X a ∧ cost Y (conv X Y) a ≤ Hsum X Y := by
  obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_sum_ne_zero (hx.2.trans_ne one_ne_zero)
  have hi0 := (hx.1 i).lt_of_ne hi'.symm
  by_contra! bad
  have h : ∑ a, X a * Hsum X Y < ∑ a, X a * cost Y (conv X Y) a := by
    refine sum_lt_sum ?_ ⟨i, hi, mul_lt_mul_of_pos_left (bad i hi0) hi0⟩
    intro a _
    rcases (hx.1 a).eq_or_lt with ha | ha
    · rw [← ha, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (bad a ha).le ha.le
  rw [← sum_mul, hx.2, one_mul, ← average_cost] at h
  exact (lt_irrefl (Hsum X Y)) h

/-- Deleting input atoms cannot create any new output atoms. -/
private theorem support_conv {X Y Z : G → ℝ} (hx : IsLaw X) (hy : IsLaw Y)
    (hs : ∀ x, X x = 0 → Z x = 0) (z : G) (hz : conv X Y z = 0) :
    conv Z Y z = 0 := by
  refine sum_eq_zero fun x _ => ?_
  have h : X x * Y (z-x) ≤ conv X Y z :=
    single_le_sum (fun i _ => mul_nonneg (hx.1 i) (hy.1 (z-i))) (mem_univ x)
  have he := le_antisymm (h.trans_eq hz) (mul_nonneg (hx.1 x) (hy.1 (z-x)))
  exact mul_eq_zero.mpr ((mul_eq_zero.mp he).imp_left (hs x))

private theorem lower_input {X Y : G → ℝ} (hx : IsLaw X) (hy : IsLaw Y)
    {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ H X) :
    ∃ Z : G → ℝ, IsLaw Z ∧ H Z = u ∧ Hsum Z Y ≤ Hsum X Y := by
  classical
  obtain ⟨a, ha, hc⟩ := good_shift hx Y
  let Z := fun (t : ℝ) (x : G) => t * X x + if x = a then 1 - t else 0
  have h0 : H (Z 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i = a <;> simp [Z, hi]
  have h1 : Z 1 = X := by funext i; simp [Z]
  have hcont : Continuous Z := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = a <;> simp only [Z, hi, ↓reduceIte] <;> fun_prop
  have hmem : u ∈ Set.Icc (H (Z 0)) (H (Z 1)) := by
    rw [h0, h1]
    exact ⟨hu, ht⟩
  obtain ⟨t, ht', he⟩ := intermediate_value_Icc zero_le_one
    (continuous_H.comp hcont).continuousOn hmem
  have hl : IsLaw (Z t) := by
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ht'.1 (hx.1 i))
        (ite_nonneg (sub_nonneg.mpr ht'.2) le_rfl)
    · simp only [Z, sum_add_distrib, ← mul_sum, hx.2, mul_one, sum_ite_eq', mem_univ,
        ↓reduceIte, add_sub_cancel]
  have hs (i : G) (hi : X i = 0) : Z t i = 0 := by
    have hne : i ≠ a := fun h => ha.ne' (h ▸ hi)
    simp [Z, hi, hne]
  refine ⟨Z t, hl, he, ?_⟩
  apply (cross_bound (hx.conv hy) (hl.conv hy) (support_conv hx hy hs)).trans
  rw [average_cost]
  calc
    _ = t * Hsum X Y + (1 - t) * cost Y (conv X Y) a := by
      have hcost : Hsum X Y = ∑ i, X i * cost Y (conv X Y) i := average_cost _ _ _
      rw [hcost]
      simp only [Z, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
        ↓reduceIte, mul_assoc, mul_sum]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht'.2)]

/-- The profile defined by lower bounds has an optimizer with both input
entropies exactly prescribed, including zero and full entropy. -/
theorem minimum_exact (G : Type*) [AddCommGroup G] [Fintype G] {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : u ≤ log (Nat.card G)) (hw : v ≤ log (Nat.card G)) :
    ∃ X Y : G → ℝ, IsLaw X ∧ IsLaw Y ∧ H X = u ∧ H Y = v ∧ Hsum X Y = minimum G u v := by
  obtain ⟨X, Y, hx, hy, hX, hY, he⟩ := minimum_attained G ht hw
  obtain ⟨A, ha, hA, h₁⟩ := lower_input hx hy hu hX
  obtain ⟨B, hb, hB, h₂⟩ := lower_input hy ha hv hY
  refine ⟨A, B, ha, hb, hA, hB, le_antisymm ?_ (minimum_le ha hb hA.ge hB.ge)⟩
  have hcomm (P Q : G → ℝ) : Hsum P Q = Hsum Q P := congrArg H (conv_comm P Q)
  rw [hcomm B A, hcomm Y A] at h₂
  exact (h₂.trans h₁).trans_eq he

end EntropySubgroups.Profile
