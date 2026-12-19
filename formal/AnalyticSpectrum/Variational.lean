import AnalyticSpectrum.Cells
import AnalyticSpectrum.Tilt

/-! Finite entropy optimization before passing to return codes.
The observation can identify many rows. All cells are occupied, but
the competing law may vanish on rows or on entire cells. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def rowTilt (g : I → J) (p : I → ℝ) (q : ℝ) : I → ℝ :=
  liftCells g p (tilt (cell g p) q)

theorem rowTilt_apply (g : I → J) (p : I → ℝ) (q : ℝ) (i : I) :
    rowTilt g p q i = p i / cell g p (g i) *
      (cell g p (g i) ^ q / ∑ j, cell g p j ^ q) := rfl

variable {g : I → J} {p a : I → ℝ} {q : ℝ}

theorem rowTilt_cells (hH : ∀ j, 0 < cell g p j) (q : ℝ) :
    cell g (rowTilt g p q) = tilt (cell g p) q := cell_lift hH _

variable [Nonempty J]

theorem rowTilt_pos (hp : ∀ i, 0 < p i) (hH : ∀ j, 0 < cell g p j) (q : ℝ)
    (i : I) : 0 < rowTilt g p q i :=
  mul_pos (div_pos (hp i) (hH (g i))) (tilt_pos hH q (g i))

theorem rowTilt_law (hp : ∀ i, 0 < p i) (hH : ∀ j, 0 < cell g p j) (q : ℝ) :
    IsLaw (rowTilt g p q) :=
  (tilt_law hH q).lift hp hH

/-- The two losses are a mismatch of the cell law and a change in conditional
proportions. This identity holds for all real orders. -/
theorem variational_gap (ha : IsLaw a) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) (q : ℝ) :
    log (powerSum (cell g p) q) - ((1 - q) * Shannon (cell g a) - q * KL a p) =
      KL (cell g a) (tilt (cell g p) q) + q * KL a (liftCells g p (cell g a)) := by
  rw [KL_chain ha.nonneg hp hH, ← tilt_gap (ha.cells g) hH q]
  ring

/-- The unscaled inequality also holds at and above one. The reference weights
may be a subprobability, as for an incomplete prefix code. -/
theorem variational_le (ha : IsLaw a) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) (hq : 0 ≤ q) :
    (1 - q) * Shannon (cell g a) - q * KL a p ≤ log (powerSum (cell g p) q) := by
  rw [← sub_nonneg, variational_gap ha hp hH q]
  exact add_nonneg
    (KL_nonneg (ha.cells g) (tilt_law hH q) (fun j _ => tilt_pos hH q j))
    (mul_nonneg hq (KL_nonneg ha ((ha.cells g).lift hp hH) (lift_support ha.nonneg hp hH)))

theorem variational_eq_iff (ha : IsLaw a) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) (hq : 0 ≤ q) :
    (1 - q) * Shannon (cell g a) - q * KL a p = log (powerSum (cell g p) q) ↔
      cell g a = tilt (cell g p) q ∧ (q = 0 ∨ a = rowTilt g p q) := by
  have hT := tilt_law hH q
  have hL := (ha.cells g).lift hp hH
  have hs := lift_support ha.nonneg hp hH
  have ht : ∀ j, 0 < cell g a j → 0 < tilt (cell g p) q j := fun j _ => tilt_pos hH q j
  rw [eq_comm, ← sub_eq_zero, variational_gap ha hp hH q,
    add_eq_zero_iff_of_nonneg (KL_nonneg (ha.cells g) hT ht) (mul_nonneg hq (KL_nonneg ha hL hs)),
    KL_eq_zero_iff (ha.cells g) hT ht, mul_eq_zero, KL_eq_zero_iff ha hL hs]
  apply and_congr_right
  intro h
  rw [h, rowTilt]

theorem rowTilt_attains (hp : ∀ i, 0 < p i) (hH : ∀ j, 0 < cell g p j) (hq : 0 ≤ q) :
    (1 - q) * Shannon (cell g (rowTilt g p q)) - q * KL (rowTilt g p q) p =
      log (powerSum (cell g p) q) :=
  (variational_eq_iff (rowTilt_law hp hH q) hp hH hq).2
    ⟨rowTilt_cells hH q, Or.inr rfl⟩

theorem variational_unique (ha : IsLaw a) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) (hq : 0 < q) :
    (1 - q) * Shannon (cell g a) - q * KL a p = log (powerSum (cell g p) q) ↔
      a = rowTilt g p q := by
  constructor
  · intro h
    exact ((variational_eq_iff ha hp hH hq.le).1 h).2.resolve_left hq.ne'
  · intro h
    rw [h]
    exact rowTilt_attains hp hH hq.le

theorem variational_zero (ha : IsLaw a) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) :
    Shannon (cell g a) = log (Fintype.card J : ℝ) ↔
      ∀ j, cell g a j = 1 / (Fintype.card J : ℝ) := by
  simpa only [sub_zero, one_mul, zero_mul, powerSum_zero, or_iff_left,
    true_or, and_true, funext_iff, tilt_zero] using
    (variational_eq_iff ha hp hH (le_refl (0 : ℝ)))

/-- The tilted row law is a strictly positive, normalized maximizer. -/
theorem finite_variational (hp : ∀ i, 0 < p i) (hH : ∀ j, 0 < cell g p j)
    (hq : 0 ≤ q) :
    (∀ i, 0 < rowTilt g p q i) ∧ (∑ i, rowTilt g p q i) = 1 ∧
    cell g (rowTilt g p q) = tilt (cell g p) q ∧
    (1 - q) * Shannon (cell g (rowTilt g p q)) - q * KL (rowTilt g p q) p =
      log (∑ j, cell g p j ^ q) ∧
    ∀ b : I → ℝ, (∀ i, 0 ≤ b i) → (∑ i, b i) = 1 →
      (1 - q) * Shannon (cell g b) - q * KL b p ≤ log (∑ j, cell g p j ^ q) :=
  ⟨rowTilt_pos hp hH q, (rowTilt_law hp hH q).total, rowTilt_cells hH q,
    rowTilt_attains hp hH hq, fun _ hb hs => variational_le ⟨hb, hs⟩ hp hH hq⟩

end AnalyticSpectrum
