import EntropySubgroups.Cover.Profile

/-!
# The first fractional packing bound

For each block we charge the loss from deleting it from an increasing
submodular profile. A newly inserted coordinate can increase this loss
only for blocks containing it. The packing constraint pays for their
total increase. The exponential bound then follows from a single chord.
-/

open Finset Real EntropyIncrements.Gauss
noncomputable section

namespace EntropySubgroups.Cover

variable {I B : Type*} [DecidableEq I] [Fintype B]

/-- Total weighted deletion loss for a profile with diminishing returns. -/
theorem deletion_packing (A : Finset I → ℝ) (hzero : A ∅ = 0) (hmono : Monotone A)
    (hinc : ∀ {s t : Finset I} {i : I}, s ⊆ t → i ∉ t →
      A (insert i t) - A t ≤ A (insert i s) - A s)
    (block : B → Finset I) (lam : B → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1) (s : Finset I) :
    (∑ j, lam j * (A s - A (s \ block j))) ≤ A s := by
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i s hi ih =>
    have hstep : 0 ≤ A (insert i s) - A s := sub_nonneg.mpr (hmono (subset_insert i s))
    calc
      _ ≤ ∑ j, (lam j * (A s - A (s \ block j)) +
            (if i ∈ block j then lam j else 0) * (A (insert i s) - A s)) := by
          refine sum_le_sum fun j _ => ?_
          by_cases hj : i ∈ block j
          · rw [if_pos hj, insert_sdiff_of_mem s hj]
            exact le_of_eq (by ring)
          · rw [if_neg hj, insert_sdiff_of_notMem s hj, zero_mul, add_zero]
            refine mul_le_mul_of_nonneg_left ?_ (hlam j)
            linarith only [hinc (sdiff_subset (s := s) (t := block j)) hi]
      _ ≤ A s + (A (insert i s) - A s) := by
          rw [sum_add_distrib, ← sum_mul]
          exact add_le_add ih (mul_le_of_le_one_left hstep (hpack i))
      _ = _ := by ring

/-- The slope is interpreted as zero in the degenerate case `K = 0`,
where the interval of interpolation is a singleton. -/
private theorem exp_chord {x K : ℝ} (hx : 0 ≤ x) (hxK : x ≤ K) :
    exp (-(2 * x)) ≤ exp (-(2 * K)) + (1 - exp (-(2 * K))) / K * (K - x) := by
  rcases (hx.trans hxK).eq_or_lt with hK | hK
  · have h : x = K := le_antisymm hxK (hK ▸ hx)
    simp [h]
  have h := convexOn_exp.2 (Set.mem_univ (-(2 * K))) (Set.mem_univ 0)
    (div_nonneg hx hK.le) (sub_nonneg.mpr ((div_le_one hK).mpr hxK)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [show x / K * -(2 * K) = -(2 * x) by field_simp] at h
  refine h.trans_eq ?_
  field_simp
  ring

variable [Fintype I]

/-- A pointwise upper bound on the complementary profile gives an
exponential packing inequality. No lower bound on the total mass is used. -/
theorem exp_packing (A F : Finset I → ℝ) (hzero : A ∅ = 0) (hmono : Monotone A)
    (hinc : ∀ {s t : Finset I} {i : I}, s ⊆ t → i ∉ t →
      A (insert i t) - A t ≤ A (insert i s) - A s)
    (hcomp : ∀ s, A sᶜ ≤ F s)
    (block : B → Finset I) (lam : B → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1) :
    (∑ j, lam j * exp (-(2 * F (block j)))) ≤
      1 + exp (-(2 * A univ)) * ((∑ j, lam j) - 1) := by
  let K := A univ
  let c := (1 - exp (-(2 * K))) / K
  have hnn (s) : 0 ≤ A s := hzero ▸ hmono (empty_subset s)
  have hK : 0 ≤ K := hnn univ
  have hc : 0 ≤ c := div_nonneg
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith only [hK]))) hK
  have hprod : c * K = 1 - exp (-(2 * K)) := by
    by_cases h : K = 0
    · simp [h]
    · exact div_mul_cancel₀ _ h
  have hdel : (∑ j, lam j * (K - A (block j)ᶜ)) ≤ K := by
    simp only [compl_eq_univ_sdiff]
    exact deletion_packing A hzero hmono hinc block lam hlam hpack univ
  calc
    _ ≤ ∑ j, (lam j * exp (-(2 * K)) + c * (lam j * (K - A (block j)ᶜ))) := by
        refine sum_le_sum fun j _ => ?_
        have hcmp := exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left (hcomp (block j)) (by norm_num : (0:ℝ) ≤ 2)))
        have h := exp_chord (hnn (block j)ᶜ) (hmono (subset_univ (block j)ᶜ))
        rw [mul_left_comm c, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hcmp.trans h) (hlam j)
    _ ≤ (∑ j, lam j) * exp (-(2 * K)) + c * K := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdel hc)
    _ = _ := by
        rw [hprod]
        dsimp [K]
        ring

variable {Ω : I → Type*} [∀ i, Fintype (Ω i)] {G : Type*} [AddCommGroup G]
  {w : ∀ i, Ω i → ℝ}

/-- First packing bound for independent finite signals on any additive
abelian group. The cost uses only the entropy doubling of the full sum. -/
theorem first_packing (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → G) (block : B → Finset I) (lam : B → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1) :
    (∑ j, lam j * exp (-(2 * D w X (block j)))) ≤
      1 + exp (-(2 * doubling (weight w) (Y X))) * ((∑ j, lam j) - 1) := by
  rw [← profile_univ]
  exact exp_packing (profile w X) (D w X) (profile_empty hsum X) (profile_mono hw hsum X)
    (profile_diminishing hw hsum X) (profile_compl_le_D hw hsum X)
    block lam hlam hpack

end EntropySubgroups.Cover
