import EntropySlopes.LabelEntropy

/-!
# Returning a fine lattice set to signal space

A uniform law on the distinct labels of level n has the same coarse
support as the original population. No multiplicities are retained in
this step. The finite doubling hypothesis controls the entropy error.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {d : ℕ} {α : Type*}

/-- The lower corner of the dyadic cube, with its original scaling. -/
def signal (n : ℕ) (z : Fin d → ℤ) (i : Fin d) : ℝ := z i / (2:ℝ)^n

theorem dyad_signal (n : ℕ) : dyad (signal (d := d) n) n = id := by
  funext z i
  simp [dyad,signal,mul_div_cancel₀ _ (show (2:ℝ)^n ≠ 0 by positivity)]

theorem signal_coarse (X : α → Fin d → ℝ) {m n : ℕ} (h : m ≤ n) :
    dyad (signal n) m ∘ dyad X n = dyad X m := by
  funext x i
  rw [Function.comp_apply,dyad_div _ h,dyad_signal,dyad_div X h]
  rfl

theorem signal_carries {m n : ℕ} (h : m ≤ n) :
    Carries id (dyad (signal (d := d) n) m) (2^d) := by
  have hc := dyad_carries (signal (d := d) n) h
  rw [dyad_signal] at hc
  exact hc

theorem labelEntropy_coarse {X : α → Fin d → ℝ} {P : Finset α} {n m r : ℕ}
    (hp : P.Nonempty) (h : m ≤ n)
    (hD : ((differences (P.image (dyad X n))).card : ℝ) ≤ 2^r * (P.image (dyad X n)).card) :
    |logCount P (dyad X m) - labelEntropy (P.image (dyad X n)) (dyad (signal n) m)| ≤
      (d+r:ℕ) := by
  have hh := labelEntropy_of_differences (hp.image (dyad X n)) (signal_carries h) hD
  simpa only [logCount,image_image,signal_coarse X h] using hh

end EntropySlopes
