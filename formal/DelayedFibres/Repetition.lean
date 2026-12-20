import DelayedFibres.Anchor
import DiagonalDimension.IndependentSum

/-! A sum bound after conditioning, including the construction of the joint law. -/
noncomputable section
namespace DelayedFibres

open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω)
variable (k : Ω → K)

theorem resample_posterior {t : Ω × Ω} (ht : 0 < (resample μ k).p t) :
    post (resample μ k) (fun t => k t.1) t =
      indep (post μ k t.1) (post μ k t.1) := by
  have hx := (maps_first μ k).positive ht
  have hm : (resample μ k).mass (cell (fun t => k t.1) t) = μ.mass (cell k t.1) :=
    (maps_first μ k).prob_map k (k t.1)
  suffices he : (post (resample μ k) (fun t => k t.1) t).p =
      (indep (post μ k t.1) (post μ k t.1)).p by
    exact (show ∀ a b : Law (Ω × Ω), a.p = b.p → a = b by
      rintro ⟨a, _, _⟩ ⟨b, _, _⟩ (h : a = b)
      subst b
      rfl) _ _ he
  funext z
  rw [post_p _ _ ht, hm]
  change (if k z.1 = k t.1 then μ.p z.1 * (post μ k z.1).p z.2 /
    μ.mass (cell k t.1) else 0) = (post μ k t.1).p z.1 * (post μ k t.1).p z.2
  rw [post_p μ k hx z.1]
  by_cases h : k z.1 = k t.1
  · rw [if_pos h, if_pos h, post_eq μ k h]
    ring
  · rw [if_neg h, if_neg h, zero_mul]

theorem resample_entropy (f : Ω × Ω → X) :
    CE (resample μ k) (fun t => k t.1) f =
      mean μ (fun x => (indep (post μ k x) (post μ k x)).H f) := by
  rw [CE_eq]
  refine (mean_eq _ ?_).trans
    (maps_first μ k (fun x => (indep (post μ k x) (post μ k x)).H f))
  intro t ht
  rw [resample_posterior _ _ ht]

variable {G : Type*} [AddCommGroup G] (v : Ω → G) (m : ℕ)

/-- Sum of m new conditional samples, with no hypothesis on the original law. -/
def rowSum (v : Ω → G) (m : ℕ) (w : Fin m → Ω) := ∑ j, v (w j)

theorem repetition :
    (iid (Fin m) μ).H (rowSum v m) ≤
      μ.H v + m * ((indep μ μ).H (difference v) - μ.H v) := by
  have hd := sum_diminishing μ (fun _ : Fin m => μ) v
    (fun _ x => -v x) univ
  have hl := (plus_ge_right μ (iid (Fin m) μ) v
    (tally (fun (_ : Fin m) x => -v x) univ)).trans hd
  have he : (iid (Fin m) μ).H (rowSum v m) =
      (iid (Fin m) μ).H (tally (fun (_ : Fin m) x => -v x) univ) := by
    apply Law.H_congr
    intro x y
    simp [tally, rowSum, sum_neg_distrib]
  rw [he]
  have hp : plus μ μ v (fun x => -v x) = (indep μ μ).H (difference v) := by
    unfold plus
    congr 1
    funext p
    exact (sub_eq_add_neg _ _).symm
  simpa only [hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hl

variable {D : Type*} [AddCommGroup D] (a : G →+ D) (u : Ω → D)

/-- Conditional addition after sharing a linear combination of two variables.
No small-doubling assumption is needed in this statement. -/
theorem anchored_sum (ha : Function.Injective a) :
    mean μ (fun x => (iid (Fin m) (post μ (anchor a u v) x)).H (rowSum v m)) ≤
      CE μ (anchor a u v) v + m *
        (μ.H (anchor a u v) + 2 * (μ.H u + μ.H v - μ.H (finer u v))
           - CE μ (anchor a u v) v) := by
  let k := anchor a u v
  have h := mean_mono μ fun x => repetition (post μ k x) v m
  rw [mean_add, mean_left, mean_sub, ← resample_entropy, ← CE_eq] at h
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left
      (sub_le_sub (anchor_difference μ a u v ha) le_rfl) (Nat.cast_nonneg _)))

end DelayedFibres
