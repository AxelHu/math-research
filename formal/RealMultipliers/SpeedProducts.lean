import RealMultipliers.Speed

/-! Multiplicative derivative bounds. A product retains the discount of
every fast letter, uniformly on any prescribed compact subset. -/

noncomputable section
open Set
namespace RealMultipliers.Speeds
open Discount

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {r θ : ℝ} {a : ι → ℝ}
    (S : Speeds Ω φ r θ a)
include S

theorem floor_rate (i : ι) : θ ≤ a i := by
  rcases S.rates i with h | ⟨h, _⟩
  · exact h.symm.le
  · exact S.strict.le.trans h.symm.le

theorem rate_nonneg (i : ι) : 0 ≤ a i := S.lower.le.trans (S.floor_rate i)

theorem rate_small (i : ι) : a i ≤ 1 := by
  rcases S.rates i with h | ⟨h, _⟩
  · exact h.le.trans S.strict.le
  · exact h.le

theorem value_lower (w : List ι) : θ ^ w.length ≤ value a w := by
  induction w with
  | nil => simp [value]
  | cons i w ih =>
    rw [List.length_cons, pow_succ', show value a (i::w) = a i * value a w by
      simp [value]]
    exact mul_le_mul (S.floor_rate _) ih (pow_nonneg S.lower.le _) (S.rate_nonneg _)

theorem value_pos (w : List ι) : 0 < value a w :=
  lt_of_lt_of_le (pow_pos S.lower _) (S.value_lower w)

theorem value_small (w : List ι) : value a w ≤ 1 := by
  induction w with
  | nil => simp [value]
  | cons i w ih =>
    rw [show value a (i::w) = a i * value a w by simp [value]]
    exact mul_le_one₀ (S.rate_small _) (S.value_pos _).le ih

theorem core_derivative (w : List ι) {x : ℂ} (hx : x ∈ core Ω φ) :
    ‖deriv (word φ w) x‖ ≤ r ^ w.length * value a w := by
  induction w with
  | nil => simp [word, value]
  | cons i w ih =>
    have h := S.family.append_deriv [i] w (S.family.core_subset hx)
    change deriv (word φ (i::w)) x = deriv (φ i) (word φ w x) * deriv (word φ w) x at h
    rw [h, norm_mul, List.length_cons, pow_succ', show value a (i::w) = a i * value a w by
      simp [value], mul_mul_mul_comm]
    exact mul_le_mul (S.cap i _ (S.family.core_stable w hx)) ih (norm_nonneg _)
      (mul_nonneg S.pos.le (S.rate_nonneg i))

theorem compact_derivative [Finite ι] {K : Set ℂ} (hK : IsCompact K) (hk : K ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : List ι, ∀ y ∈ K,
      ‖deriv (word φ w) y‖ ≤ C * (r ^ w.length * value a w) := by
  obtain ⟨x, hx⟩ := S.family.core_nonempty
  have hx' := S.family.core_subset hx
  obtain ⟨B, _, he⟩ := S.family.log_oscillation (hK.insert x) (insert_subset hx' hk)
  refine ⟨Real.exp B, Real.exp_pos _, fun w y hy => ?_⟩
  obtain ⟨t, ht, ht'⟩ := he y (mem_insert_of_mem _ hy) x (mem_insert _ _) w
  rw [← ht, norm_mul, Complex.norm_exp]
  exact mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm t).trans ht'))
    (S.core_derivative _ hx) (norm_nonneg _) (Real.exp_pos _).le

end RealMultipliers.Speeds
