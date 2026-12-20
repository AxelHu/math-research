import AnalyticOverlaps.LimitGuards
import Mathlib.Analysis.Subadditive

/-! Subadditivity is proved on actual product labels. Splitting a
word gives independent products, and their pair determines the whole
product even when the evaluation maps are not injective. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ X Y U V : Type*}

def splitWord (Λ : Type*) (m n : ℕ) :
    Row Λ (m+n) ≃ Row Λ m × Row Λ n where
  toFun w := (fun i => w (finSumFinEquiv (.inl i)), fun i => w (finSumFinEquiv (.inr i)))
  invFun uv i := Sum.elim uv.1 uv.2 (finSumFinEquiv.symm i)
  left_inv := by
    intro w
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    dsimp only
    rw [Equiv.symm_apply_apply]
    cases j <;> rfl
  right_inv := by intro uv; apply Prod.ext <;> funext i <;> simp

def pairLaw (p : X → ℝ) (q : Y → ℝ) (x : X × Y) := p x.1 * q x.2

def pairLabel (f : X → U) (g : Y → V) (x : X × Y) := (f x.1, g x.2)

lemma splitWord_law [Fintype Λ] (p : Λ → ℝ) (m n : ℕ) :
    push (splitWord Λ m n) (wordLaw p (m+n)) = pairLaw (wordLaw p m) (wordLaw p n) := by
  apply push_equiv
  intro w
  rw [wordLaw, ← Equiv.prod_comp finSumFinEquiv (fun i => p (w i)), Fintype.prod_sum_type]
  rfl

variable [Fintype X] [Fintype Y] {u : X → ℝ} {v : Y → ℝ}

lemma pair_mass (u : X → ℝ) (v : Y → ℝ) (f : X → U) (g : Y → V) (x : X) (y : Y) :
    mass (pairLaw u v) (pairLabel f g) (x,y) = mass u f x * mass v g y := by
  simp only [mass, cell, sum_filter]
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hx : f a = f x <;> by_cases hy : g b = g y <;>
    simp [pairLabel, pairLaw, hx, hy]

lemma pair_info (hu : ∀ x, 0 < u x) (hu1 : ∑ x, u x = 1)
    (hv : ∀ y, 0 < v y) (hv1 : ∑ y, v y = 1) (f : X → U) (g : Y → V) :
    info (pairLaw u v) (pairLabel f g) = info u f + info v g := by
  have ht : ∑ z, pairLaw u v z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [pairLaw, ← mul_sum, hu1, hv1, mul_one]
  have hs (x : X) (y : Y) : surprise (pairLaw u v) (pairLabel f g) (fun _ => ()) (x,y) =
      surprise u f (fun _ => ()) x + surprise v g (fun _ => ()) y := by
    simp only [surprise_blank, ht, hu1, hv1, Real.log_one, pair_mass,
      Real.log_mul (mass_pos hu _ _).ne' (mass_pos hv _ _).ne']
    ring
  unfold info entropy
  rw [Fintype.sum_prod_type, ← add_div]
  have he (x : X) (y : Y) :
      pairLaw u v (x,y) * surprise (pairLaw u v) (pairLabel f g) (fun _ => ()) (x,y) =
      (u x * surprise u f (fun _ => ()) x) * v y +
        u x * (v y * surprise v g (fun _ => ()) y) := by
    rw [hs, pairLaw]
    dsimp only
    ring
  simp only [he, sum_add_distrib, ← mul_sum, ← sum_mul, hu1, hv1, mul_one, one_mul]

end AnalyticOverlaps.Limit
