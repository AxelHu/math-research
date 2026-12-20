import AnalyticOverlaps.SlotDecoder

/-! Independent target words and the guard law. The guard is a single
finite random variable. It can contain all of the guard spellings. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {A G C : Type*} {k : ℕ}

abbrev Row (A : Type*) (k : ℕ) := Fin k → A
abbrev Sample (A G : Type*) (k : ℕ) := Row A k × G

def wordLaw (p : A → ℝ) (k : ℕ) (r : Row A k) : ℝ :=
  ∏ i, p (r i)

def law (p : A → ℝ) (q : G → ℝ) (k : ℕ) (x : Sample A G k) : ℝ :=
  wordLaw p k x.1 * q x.2

def report (c : A → C) (x : Sample A G k) : Row C k × G :=
  (fun i => c (x.1 i), x.2)

def target (i : Fin k) (x : Sample A G k) : A := x.1 i

variable {p : A → ℝ} {q : G → ℝ}

lemma wordLaw_pos (hp : ∀ a, 0 < p a) (k : ℕ) (r : Row A k) :
    0 < wordLaw p k r :=
  prod_pos (fun i _ => hp (r i))

lemma law_pos (hp : ∀ a, 0 < p a) (hq : ∀ g, 0 < q g) (k : ℕ) (x : Sample A G k) :
    0 < law p q k x :=
  mul_pos (wordLaw_pos hp k x.1) (hq x.2)

lemma wordLaw_min {μ₀ : ℝ} (hμ : 0 ≤ μ₀) (hp : ∀ a, μ₀ ≤ p a)
    (k : ℕ) (r : Row A k) : μ₀ ^ k ≤ wordLaw p k r := by
  calc
    _ = ∏ _i : Fin k, μ₀ := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => hμ) (fun i _ => hp (r i))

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
    simp [u, mass, cell, sum_filter]
  rw [show (∏ i, mass p c (r i)) = ∏ i, ∑ a, u i a by simp only [hs],
    Fintype.prod_sum (κ := fun _ : Fin k => A)]
  rw [mass, cell, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : ∀ i, c (s i) = c (r i) <;>
    simp only [u, Fintype.prod_ite_zero, wordLaw, funext_iff, he, if_true, if_false]

variable [Fintype G]

lemma law_total (hp : ∑ a, p a = 1) (hq : ∑ g, q g = 1) (k : ℕ) :
    ∑ x, law p q k x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [law, ← mul_sum, hq, mul_one, wordLaw_total hp]

lemma report_mass (p : A → ℝ) (q : G → ℝ) (c : A → C) (x : Sample A G k) :
    mass (law p q k) (report c) x = (∏ i, mass p c (x.1 i)) * q x.2 := by
  rw [← mass_row, mass, cell, sum_filter, Fintype.sum_prod_type,
      mass, cell, sum_filter, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  by_cases he : (fun i => c (r i)) = (fun i => c (x.1 i))
  · simp [report, law, he]
  · simp [report, he]

lemma log_prior (hp : ∀ a, 0 < p a) (hq : ∀ g, 0 < q g)
    (c : A → C) (x : Sample A G k) :
    log (law p q k x) - log (mass (law p q k) (report c) x) =
      ∑ i, (log (p (x.1 i)) - log (mass p c (x.1 i))) := by
  rw [report_mass, law, log_mul (wordLaw_pos hp k x.1).ne' (hq x.2).ne',
      log_mul (prod_pos (fun i _ => mass_pos hp c (x.1 i))).ne' (hq x.2).ne',
      wordLaw, log_prod (fun i _ => (hp (x.1 i)).ne'),
      log_prod (fun i _ => (mass_pos hp c (x.1 i)).ne'), sum_sub_distrib]
  ring

end AnalyticOverlaps.Slot
