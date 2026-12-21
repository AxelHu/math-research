import RestrictionMoments.Trace

/-!
# Bounding every integral moment under independent size choices
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable [Fintype E] {A B : Finset ℝ} {x : E → Space J} {w : E → ℝ}
  {T M : ℝ}

structure Ensemble (A : Finset ℝ) (x : E → Space J) (w : E → ℝ) (T M : ℝ) : Prop where
  positive : 0 < A.card
  injective : Function.Injective x
  entries : ∀ e j, x e j ∈ A
  nonneg : ∀ e, 0 ≤ w e
  peak : ∀ e, w e ≤ M
  peak_nonneg : 0 ≤ M
  total : ∑ e, w e ≤ T
  total_nonneg : 0 ≤ T

namespace Ensemble

theorem dependent (p : Ensemble A x w T M) (U : Submodule ℝ (Space J))
    (c : Space J) {q : ℕ} (h : finrank ℝ U ≤ q) :
    (∑ e, if x e - c ∈ U then w e else 0) ≤ (A.card : ℝ)^q * M := by
  have hc := (flat_card p.injective p.positive p.entries U c).trans
    (Nat.pow_le_pow_right p.positive h)
  rw [← sum_filter]
  refine (sum_le_sum (fun i _ => p.peak i)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) p.peak_nonneg

def charge (A B : Finset ℝ) (q : ℕ) (T M : ℝ) :=
  (A.card : ℝ)^q * M + T / B.card

omit [Fintype J] in
theorem charge_nonneg (p : Ensemble A x w T M) (B : Finset ℝ) (q : ℕ) :
    0 ≤ charge A B q T M :=
  add_nonneg (mul_nonneg (by positivity) p.peak_nonneg)
    (div_nonneg p.total_nonneg (by positivity))

theorem grid_step (p : Ensemble A x w T M) (hB : 0 < B.card)
    (U : Submodule ℝ (Space J)) (c : Space J) {q : ℕ} (h : finrank ℝ U ≤ q) :
    (∑ e, w e * (B.card : ℝ)^finrank ℝ (extend U (x e - c))ᗮ) ≤
       (B.card : ℝ)^finrank ℝ Uᗮ * charge A B q T M := by
  let V := (B.card : ℝ)^finrank ℝ Uᗮ
  have hv : 0 ≤ V := by unfold V; positivity
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB
  calc
    _ ≤ ∑ e, ((if x e - c ∈ U then w e else 0) * V + w e * (V / B.card)) := by
      refine sum_le_sum fun e _ => ?_
      by_cases he : x e - c ∈ U
      · rw [if_pos he, extend_eq he]
        exact le_add_of_nonneg_right (mul_nonneg (p.nonneg e) (div_nonneg hv hb.le))
      · rw [if_neg he, zero_mul, zero_add]
        unfold V
        rw [← rank_complement he, pow_succ, mul_div_cancel_right₀ _ hb.ne']
    _ ≤ (A.card : ℝ)^q * M * V + T * (V / B.card) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (p.dependent U c h) hv)
        (mul_le_mul_of_nonneg_right p.total (div_nonneg hv hb.le))
    _ = _ := by unfold charge V; ring

theorem constrained (p : Ensemble A x w T M) (hB : 0 < B.card)
    (c : Space J) (q n : ℕ) (U : Submodule ℝ (Space J)) (h : finrank ℝ U + n ≤ q) :
    trace x w c B U n ≤ (B.card : ℝ)^finrank ℝ Uᗮ * charge A B q T M ^ n := by
  induction n generalizing U with
  | zero =>
    rw [pow_zero, mul_one]
    exact trace_zero hB x w c U
  | succ n ih =>
    rw [trace_succ]
    calc
      _ ≤ ∑ e, w e * ((B.card : ℝ)^finrank ℝ (extend U (x e - c))ᗮ *
              charge A B q T M ^ n) := by
        refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih _ ?_) (p.nonneg e)
        have h' := extend_rank_le U (x e - c)
        omega
      _ ≤ ((B.card : ℝ)^finrank ℝ Uᗮ * charge A B q T M) * charge A B q T M ^ n := by
        simp_rw [← mul_assoc]
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (p.grid_step hB U c (by omega))
          (pow_nonneg (p.charge_nonneg B q) n)
      _ = _ := by rw [pow_succ', mul_assoc]

theorem centred (p : Ensemble A x w T M) (hB : 0 < B.card)
    (c : Space J) (q : ℕ) :
    (∑ u : J → B, bin x w c (sample u) ^ q) ≤
      (Fintype.card (J → B) : ℝ) * charge A B q T M ^ q := by
  rw [← trace_bot]
  have h := p.constrained hB c q q ⊥ (by simp)
  rw [Submodule.bot_orthogonal_eq_top, finrank_top] at h
  simpa [Space, Fintype.card_fun, finrank_euclideanSpace] using h

end Ensemble

end
end RestrictionMoments
