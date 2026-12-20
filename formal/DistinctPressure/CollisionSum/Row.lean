import DistinctPressure.CollisionSum.Condition

/-! Tensorization over the independent target slots.
The finite product-law identities reuse the argument and notation of
AnalyticOverlaps.SlotPrior, adapted to the label entropy in Kernel. -/

noncomputable section
namespace DistinctPressure.CollisionSum

open Finset Real
open scoped Classical

variable {A G C V Z : Type*} {k : ℕ}

abbrev Row (A : Type*) (k : ℕ) := Fin k → A

def wordLaw (p : A → ℝ) (k : ℕ) (r : Row A k) : ℝ :=
  ∏ i, p (r i)

variable {p : A → ℝ}

lemma wordLaw_pos (hp : ∀ a, 0 < p a) (k : ℕ) (r : Row A k) :
    0 < wordLaw p k r :=
  prod_pos (fun i _ => hp (r i))

variable [Fintype A]

lemma wordLaw_total (hp : ∑ a, p a = 1) (k : ℕ) : ∑ r, wordLaw p k r = 1 := by
  have he := Fintype.prod_sum (κ := fun _ : Fin k => A) (fun _ a => p a)
  simpa only [hp, prod_const_one, wordLaw] using he.symm

lemma wordLaw_marginal (hp : ∑ a, p a = 1) (i : Fin k) (f : A → ℝ) :
    ∑ r, wordLaw p k r * f (r i) = ∑ a, p a * f a := by
  let u := fun (j : Fin k) (a : A) => p a * (if i = j then f a else 1)
  have hs (j : Fin k) : ∑ a, u j a = if i = j then ∑ a, p a * f a else 1 := by
    by_cases he : i = j <;> simp [u, he, hp]
  calc
    _ = ∑ r : Row A k, ∏ j, u j (r j) := by
      refine sum_congr rfl fun r _ => ?_
      simp only [u, prod_mul_distrib, Fintype.prod_ite_eq, wordLaw]
    _ = ∏ j, ∑ a, u j a := (Fintype.prod_sum (κ := fun _ : Fin k => A) u).symm
    _ = _ := by simp only [hs, Fintype.prod_ite_eq]

lemma mass_row (p : A → ℝ) (c : A → C) (r : Row A k) :
    mass (wordLaw p k) (fun s i => c (s i)) r = ∏ i, mass p c (r i) := by
  let u := fun (i : Fin k) (a : A) => if c a = c (r i) then p a else 0
  have hs (i : Fin k) : ∑ a, u i a = mass p c (r i) := by
    simp [u, mass, sum_filter]
  rw [show (∏ i, mass p c (r i)) = ∏ i, ∑ a, u i a by simp only [hs],
    Fintype.prod_sum (κ := fun _ : Fin k => A)]
  rw [mass, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : ∀ i, c (s i) = c (r i) <;>
    simp only [u, Fintype.prod_ite_zero, wordLaw, funext_iff, he, if_true, if_false]


lemma entropy_row (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (v : A → V) (k : ℕ) :
    entropy (wordLaw p k) (fun r i => v (r i)) = k * entropy p v := by
  have hs (r : Row A k) :
      log (mass (wordLaw p k) (fun s i => v (s i)) r) =
        ∑ i, log (mass p v (r i)) := by
    rw [mass_row, log_prod (fun i _ => (mass_pos hp v (r i)).ne')]
  have hm (i : Fin k) :
      ∑ r, wordLaw p k r * log (mass p v (r i)) =
        ∑ x, p x * log (mass p v x) :=
    wordLaw_marginal hp1 i (fun x => log (mass p v x))
  simp only [entropy, hs, mul_sum]
  rw [sum_comm]
  simp only [hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma conditional_row (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (c : A → C) (v : A → V) (k : ℕ) :
    conditional (wordLaw p k) (fun r i => c (r i)) (fun r i => v (r i)) =
      k * conditional p c v := by
  have h :
      entropy (wordLaw p k) (fun r => (fun i => c (r i), fun i => v (r i))) =
        entropy (wordLaw p k) (fun r i => (c (r i), v (r i))) := by
    apply entropy_same
    intro x y
    simp only [Prod.mk.injEq, funext_iff, forall_and]
  unfold conditional
  rw [h, entropy_row hp hp1 (fun x => (c x, v x)), entropy_row hp hp1 c, mul_sub]

/-- The source and report are evaluated on actual rows, conditional on all
coarse coordinates. Both the number of rows and the fiber sizes can be large. -/
theorem row_entropy [Fintype C] [Fintype V] [Nonempty V] [Fintype G]
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (c : A → C) (v : A → V) (z : G → Row A k → Z) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ x y, (∀ i, c (y i) = c (x i)) →
      collision q z x y ≤ a ^ hamming (fun i => v (x i)) (fun i => v (y i))) :
    k * conditional p c v ≤
      reported (wordLaw p k) q (fun r i => c (r i)) z +
        k * (log (1 + ((Fintype.card V : ℝ) - 1) * a) / log 2) := by
  have hh := conditional_le_of_hamming (wordLaw_pos hp k) (wordLaw_total hp1 k)
    hq hq1 (fun r i => c (r i)) (fun r i => v (r i)) z ha
    (fun x y he => hc x y (fun i => congrFun he i))
  rw [conditional_row hp hp1, Fintype.card_fin] at hh
  exact hh

end DistinctPressure.CollisionSum
