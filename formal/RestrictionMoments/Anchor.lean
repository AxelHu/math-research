import RestrictionMoments.Feasible

/-!
# High moments about a fixed shifted bin
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable [Fintype E] {A B : Finset ℝ} {x : E → Space J} {a w : E → ℝ}
    {s : Finset (J → B)} {U : Submodule ℝ (Space J)} {T M : ℝ}

structure Table (A : Finset ℝ) (x : E → Space J) (a w : E → ℝ) (T M : ℝ) : Prop where
  positive : 0 < A.card
  injective : ∀ i j, x i = x j → a i = a j → i = j
  entries : ∀ e j, x e j ∈ A
  nonneg : ∀ e, 0 ≤ w e
  peak : ∀ e, w e ≤ M
  peak_nonneg : 0 ≤ M
  total : ∑ e, w e ≤ T
  total_nonneg : 0 ≤ T

namespace Table

open Ensemble (charge)

theorem active_weight (p : Table A x a w T M) (hs : Feasible s U)
    (c : E) {q : ℕ} (h : finrank ℝ U ≤ q) :
    (∑ e, if e ∈ active x a s U c then w e else 0) ≤ (A.card : ℝ)^q * M := by
  have hc := (hs.card p.positive p.injective p.entries c).trans
    (Nat.pow_le_pow_right p.positive h)
  rw [← sum_filter, show (univ.filter (fun e => e ∈ active x a s U c)) =
    active x a s U c by ext; simp]
  refine (sum_le_sum (fun i _ => p.peak i)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) p.peak_nonneg

omit [Fintype J] in
theorem budget_nonneg (p : Table A x a w T M) (B : Finset ℝ) (q : ℕ) :
    0 ≤ charge A B q T M :=
  add_nonneg (mul_nonneg (by positivity) p.peak_nonneg)
    (div_nonneg p.total_nonneg (by positivity))

theorem recursive (p : Table A x a w T M) (hB : 0 < B.card)
    (c : E) (q n : ℕ) (U : Submodule ℝ (Space J))
    (h : finrank ℝ U + n ≤ q) (s : Finset (J → B)) (hs : Feasible s U) :
    (∑ u ∈ s, mass (shifted x a (sample u)) w (shifted x a (sample u) c) ^ n) ≤
      (B.card : ℝ)^finrank ℝ Uᗮ * charge A B q T M ^ n := by
  induction n generalizing U s with
  | zero =>
    simp only [pow_zero, mul_one, sum_const, nsmul_eq_mul]
    exact_mod_cast sample_grid hB s Uᗮ hs
  | succ n ih =>
    let V := (B.card : ℝ)^finrank ℝ Uᗮ
    let L := charge A B q T M ^ n
    have hV : 0 ≤ V := by unfold V; positivity
    have hL : 0 ≤ L := pow_nonneg (p.budget_nonneg B q) n
    have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB
    simp_rw [pow_succ' _ n]
    rw [mass_slice]
    calc
      _ ≤ ∑ e, (((if e ∈ active x a s U c then w e else 0) * V +
              w e * (V / B.card)) * L) := by
        refine sum_le_sum fun e _ => ?_
        have h' := extend_rank_le U (x e - x c)
        have he := ih _ (by omega : finrank ℝ (extend U (x e - x c)) + n ≤ q)
          _ (hs.refine_slice x a c e)
        have hw := mul_le_mul_of_nonneg_left he (p.nonneg e)
        by_cases hdep : x e - x c ∈ U
        · by_cases hne : (slice x a s c e).Nonempty
          · have hm : e ∈ active x a s U c := mem_filter.mpr
              ⟨mem_univ _, hdep, hne⟩
            rw [if_pos hm]
            rw [extend_eq hdep, ← mul_assoc] at hw
            exact hw.trans (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (mul_nonneg (p.nonneg e) (div_nonneg hV hb.le))) hL)
          · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, mul_zero]
            apply mul_nonneg _ hL
            have h0 : 0 ≤ w e := p.nonneg e
            split <;> positivity
        · have hm : e ∉ active x a s U c := fun hem => hdep (mem_filter.mp hem).2.1
          rw [if_neg hm, zero_mul, zero_add]
          rw [← mul_assoc] at hw
          apply hw.trans
          unfold V L
          rw [← rank_complement hdep, pow_succ, mul_div_cancel_right₀ _ hb.ne']
      _ ≤ ((A.card : ℝ)^q * M * V + T * (V / B.card)) * L := by
        rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_right (p.active_weight hs c (by omega)) hV)
            (mul_le_mul_of_nonneg_right p.total (div_nonneg hV hb.le))) hL
      _ = _ := by unfold V L charge; ring

theorem anchored (p : Table A x a w T M) (hB : 0 < B.card)
    (c : E) (q : ℕ) :
    (∑ u : J → B, mass (shifted x a (sample u)) w (shifted x a (sample u) c) ^ q) ≤
      (Fintype.card (J → B) : ℝ) * charge A B q T M ^ q := by
  have hs : Feasible (univ : Finset (J → B)) ⊥ := by
    intro u _ v _
    rw [Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  have h := p.recursive hB c q q ⊥ (by simp) _ hs
  rw [Submodule.bot_orthogonal_eq_top, finrank_top] at h
  simpa [Space, Fintype.card_fun, finrank_euclideanSpace] using h

end Table

end
end RestrictionMoments
