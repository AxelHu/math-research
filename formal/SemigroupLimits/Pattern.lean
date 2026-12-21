import SemigroupLimits.Incidence

/-!
# Witnesses for a relation and the row norm

A pattern specifies which multipliers a row sees and how the row
recovers a frequency. Invalid choices of multipliers give 'none'.
We require uniqueness of the incident multipliers at a valid frequency,
not uniqueness of a global representation by a pattern.
-/

namespace SemigroupLimits

noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {I A D B : Type*}

theorem sum_by_match [Fintype A] [Fintype D] (F : A → ℝ) (G : D → ℝ)
    (R : A → D → Prop) (hg : ∀ d, 0 ≤ G d)
    (hu : ∀ a b d, R a d → R b d → a = b)
    (he : ∀ a, 0 < F a → ∃ d, R a d ∧ F a ≤ G d) :
    ∑ a, F a ≤ ∑ d, G d := by
  let T (a : A) (d : D) := if R a d then G d else 0
  have ht : ∀ a d, 0 ≤ T a d := by
    intro a d
    dsimp [T]
    split
    · exact hg d
    · exact le_rfl
  calc
    _ ≤ ∑ a, ∑ d, T a d := by
      apply sum_le_sum
      intro a _
      rcases le_or_gt (F a) 0 with h | h
      · exact h.trans (sum_nonneg fun d _ => ht a d)
      obtain ⟨d, hd, hd'⟩ := he a h
      have hsum := single_le_sum (s := univ) (f := T a) (fun j _ => ht a j) (mem_univ d)
      exact hd'.trans ((if_pos hd : T a d = G d) ▸ hsum)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro d _
      by_cases h : ∃ a, R a d
      · obtain ⟨a, ha⟩ := h
        rw [sum_eq_single_of_mem a (mem_univ _) (by
          intro b _ hne
          exact if_neg (fun hb => hne (hu b a d hb ha)))]
        exact le_of_eq (if_pos ha)
      · rw [sum_eq_zero (fun a _ => if_neg (fun ha => h ⟨a, ha⟩))]
        exact hg d

/-- Rows index factors of a product. Columns index primitive blocks.
Values in A are allowed multipliers and B labels the frequencies. -/
structure Pattern (n : ℕ) (I A B : Type*) where
  hit : I → Fin n → Prop
  read : I → (Fin n → A) → Option B
  twice : ∀ k, ∃ p q, p ≠ q ∧ hit p k ∧ hit q k
  local_read : ∀ i x y, (∀ k, hit i k → x k = y k) → read i x = read i y
  recover : ∀ i x y b, read i x = some b → read i y = some b →
    ∀ k, hit i k → x k = y k

namespace Pattern

variable (P : Pattern n I A B)

def row (w : B → ℝ) (i : I) (x : Fin n → A) : ℝ :=
  match P.read i x with
  | some b => w b
  | none => 0

theorem row_nonneg {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (i : I) (x : Fin n → A) :
    0 ≤ P.row w i x := by
  unfold row
  split
  · exact hw _
  · exact le_rfl

theorem row_sees (w : B → ℝ) (i : I) : Sees (P.hit i) (P.row w i) := by
  intro x y h
  simp only [row, P.local_read i x y h]

variable [Fintype A] [Fintype B]

theorem row_mass (d : A) (w : B → ℝ) (i : I) :
    mass d (P.hit i) (P.row w i) ≤ ∑ b, w b ^ 2 := by
  let valid (x : Fin n → A) := ∀ k, ¬ P.hit i k → x k = d
  apply sum_by_match _ _ (fun x b => valid x ∧ P.read i x = some b)
    (fun _ => sq_nonneg _)
  · intro x y b hx hy
    funext k
    by_cases hk : P.hit i k
    · exact P.recover i x y b hx.2 hy.2 k hk
    · exact (hx.1 k hk).trans (hy.1 k hk).symm
  · intro x h
    by_cases hx : valid x
    · rw [if_pos hx] at h ⊢
      cases hr : P.read i x with
      | none => simp [row, hr] at h
      | some b => exact ⟨b, ⟨hx, rfl⟩, by simp [row, hr]⟩
    · rw [if_neg hx] at h
      exact (lt_irrefl _ h).elim

theorem bound [Fintype I] (d : A) (w : I → B → ℝ) (hw : ∀ i b, 0 ≤ w i b) :
    ∑ x, ∏ i, P.row (w i) i x ≤ ∏ i, √(∑ b, w i b ^ 2) := by
  apply (incidence_sum d P.hit _ (fun i => P.row_sees (w i) i)
    (fun i => P.row_nonneg (hw i) i) P.twice).trans
  exact prod_le_prod (fun _ _ => Real.sqrt_nonneg _)
    (fun i _ => Real.sqrt_le_sqrt (P.row_mass d (w i) i))

end Pattern

end
end SemigroupLimits
