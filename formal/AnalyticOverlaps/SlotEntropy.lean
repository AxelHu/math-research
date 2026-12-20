import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite conditional entropy and the cost of a decoder on each observed cell.
Logarithms are natural in intermediate estimates. The final entropy is in bits. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {X A C : Type*} [Fintype X]

/-- All possible samples with the same observation. -/
def cell (f : X → C) (x : X) : Finset X :=
  univ.filter fun y => f y = f x

@[simp] lemma mem_cell {f : X → C} {x y : X} :
    y ∈ cell f x ↔ f y = f x := by
  simp [cell]

def mass (w : X → ℝ) (f : X → C) (x : X) : ℝ :=
  ∑ y ∈ cell f x, w y

/-- Information carried by the true label given the observation, in nats. -/
def surprise (w : X → ℝ) (a : X → A) (f : X → C) (x : X) : ℝ :=
  log (mass w f x) - log (mass w (fun y => (f y, a y)) x)

/-- Shannon conditional entropy, in bits. -/
def entropy (w : X → ℝ) (a : X → A) (f : X → C) : ℝ :=
  (∑ x, w x * surprise w a f x) / log 2

variable {w : X → ℝ}

lemma mass_ge (hw : ∀ x, 0 < w x) (f : X → C) (x : X) :
    w x ≤ mass w f x :=
  single_le_sum (fun y _ => (hw y).le) (mem_cell.mpr rfl)

lemma mass_pos (hw : ∀ x, 0 < w x) (f : X → C) (x : X) :
    0 < mass w f x :=
  (hw x).trans_le (mass_ge hw f x)

lemma mass_mono (hw : ∀ x, 0 < w x) {a : X → A} {f : X → C}
    {x : X} (h : ∀ y, a y = a x → f y = f x) :
    mass w a x ≤ mass w f x := by
  exact sum_le_sum_of_subset_of_nonneg
    (fun y hy => mem_cell.mpr (h y (mem_cell.mp hy))) (fun y _ _ => (hw y).le)

lemma mass_le_one (hw : ∀ x, 0 < w x) (hw1 : ∑ x, w x = 1)
    (f : X → C) (x : X) : mass w f x ≤ 1 := by
  rw [← hw1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => (hw y).le)

lemma mass_congr {a : X → A} {f : X → C} {x y : X}
    (h : ∀ z, a z = a x ↔ f z = f y) :
    mass w a x = mass w f y := by
  have he : cell a x = cell f y := by
    ext z
    simp only [mem_cell, h]
  rw [mass, mass, he]

lemma mass_same {f : X → C} {x y : X} (h : f x = f y) :
    mass w f x = mass w f y :=
  mass_congr fun z => by rw [h]

lemma surprise_nonneg (hw : ∀ x, 0 < w x) (a : X → A) (f : X → C) (x : X) :
    0 ≤ surprise w a f x := by
  unfold surprise
  exact sub_nonneg.mpr (log_le_log (mass_pos hw _ _)
    (mass_mono hw (fun _ hy => congrArg Prod.fst hy)))

lemma entropy_nonneg (hw : ∀ x, 0 < w x) (a : X → A) (f : X → C) :
    0 ≤ entropy w a f := by
  exact div_nonneg (sum_nonneg (fun x _ => mul_nonneg (hw x).le
    (surprise_nonneg hw a f x))) (log_nonneg (by norm_num))

lemma exchange_mass (w u : X → ℝ) (f : X → C) :
    ∑ x, u x * mass w f x = ∑ x, w x * mass u f x := by
  simp only [mass, cell, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by
    by_cases he : f x = f y
    · simp [he, mul_comm]
    · simp [he, Ne.symm he]))

/-- A decoder assigns a positive weight to the true target for each sample.
On any one observation cell these weights are dominated by a subprobability
on the alphabet. -/
def Decoder [Fintype A] (a : X → A) (f : X → C) (d : X → ℝ) : Prop :=
  (∀ x, 0 < d x) ∧ ∀ x, ∃ r : A → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i, r i) ≤ 1 ∧
      ∀ y, f y = f x → d y ≤ r (a y)

variable [Fintype A] {a : X → A} {f : X → C} {d : X → ℝ}

lemma decoder_mass (hw : ∀ x, 0 < w x) (hd : Decoder a f d) (x : X) :
    mass (fun y => w y / mass w (fun z => (f z, a z)) y * d y) f x ≤ 1 := by
  obtain ⟨r, hr, hr1, hbd⟩ := hd.2 x
  unfold mass
  rw [← sum_fiberwise (cell f x) a]
  refine le_trans (sum_le_sum ?_) hr1
  intro i _
  let S := (cell f x).filter (fun y => a y = i)
  rcases S.eq_empty_or_nonempty with he | ⟨y, hy⟩
  · simp only [show (cell f x).filter (fun y => a y = i) = ∅ from he, sum_empty]
    exact hr i
  have hsum : 0 < ∑ z ∈ S, w z := sum_pos (fun z _ => hw z) ⟨y, hy⟩
  calc
    _ ≤ ∑ z ∈ S, w z / (∑ t ∈ S, w t) * r i := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hx, hi⟩ := mem_filter.mp hz
      have hc : cell (fun t => (f t, a t)) z = S := by
        ext t
        simp [S, mem_cell.mp hx, hi]
      rw [hc]
      exact mul_le_mul_of_nonneg_left (by simpa only [hi] using hbd z (mem_cell.mp hx))
        (div_nonneg (hw z).le hsum.le)
    _ = r i := by
      simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hsum.ne', one_mul]

/-- Conditional cross entropy. No lower bound on the probabilities of
the observed cells is used. -/
theorem decoder_log (hw : ∀ x, 0 < w x) (hd : Decoder a f d) :
    (∑ x, w x * (surprise w a f x + log (d x))) ≤ 0 := by
  let u := fun x => w x / mass w (fun y => (f y, a y)) x * d x
  calc
    _ ≤ ∑ x, (u x * mass w f x - w x) := by
      refine sum_le_sum fun x _ => ?_
      have hp := mass_pos hw f x
      have hq := mass_pos hw (fun y => (f y, a y)) x
      have ht := hd.1 x
      have hl := log_le_sub_one_of_pos (div_pos (mul_pos hp ht) hq)
      rw [log_div (mul_pos hp ht).ne' hq.ne', log_mul hp.ne' ht.ne'] at hl
      unfold surprise
      rw [show log (mass w f x) - log (mass w (fun y => (f y, a y)) x) + log (d x) =
          log (mass w f x) + log (d x) - log (mass w (fun y => (f y, a y)) x) by ring]
      refine (mul_le_mul_of_nonneg_left hl (hw x).le).trans_eq ?_
      dsimp [u]
      ring
    _ ≤ 0 := by
      rw [sum_sub_distrib, exchange_mass]
      exact sub_nonpos.mpr (sum_le_sum fun x _ =>
        mul_le_of_le_one_right (hw x).le (decoder_mass hw hd x))

end AnalyticOverlaps.Slot
