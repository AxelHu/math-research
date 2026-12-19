import ChainDynamics.Stability.Comparison
import Mathlib.Data.Finset.Interval
import Mathlib.Order.LatticeIntervals

/-! The Boolean lattice on positions 0,...,d-1. An alternating modular
function takes only 0 and 1 on the prefix chain. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Boolean

open MeasureTheory Finset

scoped instance : MeasurableSpace (Finset ℕ) := ⊤

scoped instance : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩

abbrev X (d : ℕ) := Set.Iic (range d)

def D (d : ℕ) : Dimension (X d) where
  dim := fun x => x.val.card
  strict := fun _ _ h => card_lt_card h
  modular := fun x y => card_inter_add_card_union x.val y.val

theorem top_rank (d : ℕ) : (D d).dim ⊤ = d := card_range d

theorem hd (d : ℕ) : Measurable (D d).dim := measurable_of_countable _

theorem op (d : ℕ) : Operations (X d) :=
  ⟨measurable_of_countable _, measurable_of_countable _⟩

variable {d : ℕ}

theorem test (f : X d → ℝ) : Test f := by
  intro μ _
  have hi : IntegrableOn f (↑(Finset.univ : Finset (X d))) μ := IntegrableOn.finset
  simpa only [coe_univ, integrableOn_univ] using hi

def initialPart (d j : ℕ) : X d := ⟨range (min d j), range_mono (min_le_left _ _)⟩

def isInitial (x : X d) : Prop := ∀ i j : ℕ, i ≤ j → j ∈ x.val → i ∈ x.val

theorem initialPart_mono (d : ℕ) : Monotone (initialPart d) :=
  fun _ _ h => range_mono (min_le_min_left _ h)

theorem isInitial_part (d j : ℕ) : isInitial (initialPart d j) := by
  intro i k hik hk
  exact mem_range.mpr (hik.trans_lt (mem_range.mp hk))

theorem initial_range (x : X d) (hx : isInitial x) : ∃ k, x.val = range k := by
  by_cases h : x.val.Nonempty
  · refine ⟨x.val.max' h + 1, ?_⟩
    ext i
    rw [mem_range, Nat.lt_succ_iff]
    exact ⟨fun hi => le_max' _ _ hi, fun hi => hx i _ hi (max'_mem _ h)⟩
  · exact ⟨0, not_nonempty_iff_eq_empty.mp h⟩

def digit (i : ℕ) (x : X d) : ℝ := if i ∈ x.val then 1 else 0

theorem digit_modular (i : ℕ) (x y : X d) :
    digit i (x ⊓ y) + digit i (x ⊔ y) = digit i x + digit i y := by
  change (if i ∈ x.val ∩ y.val then (1 : ℝ) else 0) +
    (if i ∈ x.val ∪ y.val then 1 else 0) = _
  by_cases hx : i ∈ x.val <;> by_cases hy : i ∈ y.val <;> simp [digit, hx, hy]

def sign (i : ℕ) : ℝ := if i % 2 = 0 then 1 else -1

def alternating (x : X d) : ℝ := ∑ i ∈ x.val, sign i

theorem alternating_modular (x y : X d) :
    alternating (x ⊓ y) + alternating (x ⊔ y) = alternating x + alternating y := by
  rw [add_comm]
  exact sum_union_inter

theorem alternating_range : ∀ k : ℕ, (∑ i ∈ range k, sign i) = ((k % 2 : ℕ) : ℝ)
  | 0 => by simp
  | 1 => by norm_num [sign]
  | k + 2 => by
    rw [sum_range_succ, sum_range_succ, alternating_range k]
    have hk : (k + 2) % 2 = k % 2 := by omega
    rw [hk]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with he | he
    · have he' : (k + 1) % 2 = 1 := by omega
      simp [sign, he, he']
    · have he' : (k + 1) % 2 = 0 := by omega
      simp [sign, he, he']

def positive (d : ℕ) : X d := ⟨(range d).filter fun i => i % 2 = 0, filter_subset _ _⟩

def negative (d : ℕ) : X d := ⟨(range d).filter fun i => i % 2 ≠ 0, filter_subset _ _⟩

theorem alternating_gap (d : ℕ) :
    alternating (positive d) - alternating (negative d) = d := by
  unfold alternating positive negative
  dsimp only
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  calc
    _ = ∑ _i ∈ range d, (1 : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i % 2 = 0 <;> simp [sign, h]
    _ = _ := by simp

theorem alternating_negative (d : ℕ) :
    alternating (negative d) = -((d / 2 : ℕ) : ℝ) := by
  have he : alternating (positive d) + alternating (negative d) = ((d % 2 : ℕ) : ℝ) := by
    unfold alternating positive negative
    dsimp only
    rw [sum_filter_add_sum_filter_not, alternating_range]
  have hr : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) + ((d % 2 : ℕ) : ℝ) := by
    exact_mod_cast (show d = 2 * (d / 2) + d % 2 by omega)
  linarith only [he, hr, alternating_gap d]

def event (x : X d) : ℝ := if alternating x = 0 then 0 else 1

theorem event_initial (x : X d) (hx : isInitial x) : event x = alternating x := by
  obtain ⟨k, hk⟩ := initial_range x hx
  unfold event alternating
  rw [hk, alternating_range]
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with he | he <;> simp [he]

theorem event_negative (hd' : 2 ≤ d) : event (negative d) = 1 := by
  have h : (0 : ℝ) < ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d / 2 by omega)
  unfold event
  rw [alternating_negative, if_neg (neg_ne_zero.mpr h.ne')]

end AnalyticSpectrum.Uncross.Boolean
