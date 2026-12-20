import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A sufficient criterion for obstruction of a joint rate window.
The input is a pair of local covering inequalities, one uniform and
the other only at selected outer scales. No assumption is made about
the monotonicity of a dimension in its window parameter.
-/
namespace NoSingleWindow

structure Width (w : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < t → 0 < w t
  mono : ∀ t u, 0 < t → t ≤ u → w t ≤ w u
  ratio : ∀ t u, 0 < t → t ≤ u → w u * t ≤ w t * u
  grows : ∀ V : ℝ, ∃ T : ℝ, ∀ t, T ≤ t → V ≤ w t

/-- N is the delay, r accounts for the grid loss including constants,
and T is an outer level where the visible digits can be prescribed. -/
structure Estimates (F : ℝ → ℝ → ℝ) (s : ℝ) (N r T : ℕ → ℝ) : Prop where
  delay : ∀ j, 0 < N j
  loss : ∀ j, 0 ≤ r j
  later : ∀ j, N j ≤ T j
  grows : ∀ t : ℝ, ∃ J, ∀ j ≥ J, t ≤ N j
  small : ∀ C : ℝ, 0 < C → ∃ J, ∀ j ≥ J, C * r j * T j ≤ N j * N j
  upper : ∀ J : ℕ, ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ v ≥ (1 : ℝ),
    ∃ j ≥ J, (N j ≤ 2*t ∨ N j ≤ 4*v) ∧ F t v ≤ s*v + r j
  lower : ∀ ε : ℝ, 0 < ε → ∃ (J : ℕ) (V : ℝ), ∀ j ≥ J, ∀ v ≥ V,
    v ≤ N j → (s-ε)*v ≤ F (T j) v

def AllLower (F : ℝ → ℝ → ℝ) (s : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ t₀ : ℝ, ∃ t ≥ t₀,
    0 < t ∧ (s-ε)*(a*w t) ≤ F t (a*w t)

def AllUpper (F : ℝ → ℝ → ℝ) (s : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀,
    ∀ v ≥ a*w t, F t v ≤ (s+ε)*v

variable {F : ℝ → ℝ → ℝ} {s : ℝ} {w : ℝ → ℝ} {N r T : ℕ → ℝ}

theorem confinement (bounds : Estimates F s N r T) (width : Width w) :
    AllLower F s w ∨ AllUpper F s w := by
  by_cases grow : ∀ C : ℝ, 0 < C → ∃ J, ∀ j ≥ J, C * r j ≤ w (N j / 2)
  · right
    intro a ha ε he
    obtain ⟨J, hJ⟩ := grow (1 / (a*ε)) (by positivity)
    obtain ⟨K, hK⟩ := bounds.small (4 / ε) (by positivity)
    obtain ⟨t₁, ht₁⟩ := bounds.upper (max J K)
    obtain ⟨t₂, ht₂⟩ := width.grows (1/a)
    refine ⟨max t₁ t₂, ?_⟩
    intro t ht v hv
    obtain ⟨ht₁', ht₂'⟩ := max_le_iff.mp ht
    have hv' : 1 ≤ v := by
      have h := (div_le_iff₀ ha).mp (ht₂ t ht₂')
      linarith
    obtain ⟨j, hj, cases, cost⟩ := ht₁ t ht₁' v hv'
    obtain ⟨hj₁, hj₂⟩ := max_le_iff.mp hj
    suffices r j ≤ ε*v by linarith
    rcases cases with ht' | hv''
    · have gap := (hJ j hj₁).trans
        (width.mono _ _ (half_pos (bounds.delay j)) (by linarith : N j / 2 ≤ t))
      rw [div_mul_eq_mul_div, one_mul] at gap
      have h := (div_le_iff₀ (by positivity : 0 < a*ε)).mp gap
      linarith [mul_le_mul_of_nonneg_left hv he.le]
    · have b := mul_le_mul_of_nonneg_left (bounds.later j)
        (show 0 ≤ 4/ε*r j from mul_nonneg (by positivity) (bounds.loss j))
      have z := le_of_mul_le_mul_right (b.trans (hK j hj₂)) (bounds.delay j)
      rw [div_mul_eq_mul_div] at z
      have h := (div_le_iff₀ he).mp z
      linarith [mul_le_mul_of_nonneg_left hv'' he.le]
  · left
    push Not at grow
    obtain ⟨C, hc, rare⟩ := grow
    intro a ha ε he t₀
    obtain ⟨J, V, hJ⟩ := bounds.lower ε he
    obtain ⟨t₁, ht₁⟩ := width.grows (V/a)
    obtain ⟨K, hK⟩ := bounds.grows (max t₀ t₁)
    obtain ⟨I, hI⟩ := bounds.small (2*a*C) (by positivity)
    obtain ⟨j, hj, low⟩ := rare (max J (max K I))
    obtain ⟨hj₁, hj'⟩ := max_le_iff.mp hj
    obtain ⟨hj₂, hj₃⟩ := max_le_iff.mp hj'
    obtain ⟨h₀, h₁⟩ := max_le_iff.mp ((hK j hj₂).trans (bounds.later j))
    have nt := bounds.delay j
    have tt := nt.trans_le (bounds.later j)
    refine ⟨T j, h₀, tt, hJ j hj₁ _ ?_ ?_⟩
    · have h := (div_le_iff₀ ha).mp (ht₁ _ h₁)
      rwa [mul_comm]
    · have slope := width.ratio _ _ (half_pos nt)
        (by linarith [bounds.later j] : N j / 2 ≤ T j)
      have hi := slope.trans (mul_le_mul_of_nonneg_right low.le tt.le)
      apply le_of_mul_le_mul_right _ nt
      linarith [mul_le_mul_of_nonneg_left hi ha.le, hI j hj₃]

end NoSingleWindow
