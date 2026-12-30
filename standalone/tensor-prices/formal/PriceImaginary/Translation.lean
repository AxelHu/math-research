module
public import PriceImaginary.Moment
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Counting translated line phases

The negative rows lie in a common subspace and the positive rows
occupy distinct nonzero cosets. This gives an exact histogram before
and after summing over the nonzero scalar parameter.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Finset Complex

variable {K H V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The exponent of the fourth-root phase attached to a subspace. -/
noncomputable def lineHit (L : Submodule K V) (x : V) : ℤ := by
  classical
  exact if x ∈ L then 1 else 0

/-- A simultaneous translation and scaling of two lists. -/
def translated (P Q : H → V) (t : K) (v : V) : (H → V) × (H → V) :=
  (fun i => v + t • P i, fun i => v + t • Q i)

variable [Fintype H] (L : Submodule K V) (P Q : H → V)

private theorem summand
    (hp : ∀ i, P i ∉ L) (hq : ∀ i, Q i ∈ L)
    (hsep : ∀ i j, i ≠ j → P i - P j ∉ L)
    {t : K} (ht : t ≠ 0) (v : V) (f : ℤ → ℂ) :
    f (imbalance (lineHit L) (translated P Q t v)) =
      f 0 + (lineHit L v : ℂ) * (f (-(Fintype.card H : ℤ)) - f 0) +
      ∑ i, (lineHit L (v + t • P i) : ℂ) * (f 1 - f 0) := by
  classical
  have hneg (i : H) : lineHit L (v + t • Q i) = lineHit L v := by
    simp [lineHit, L.add_mem_iff_left (L.smul_mem t (hq i))]
  by_cases hv : v ∈ L
  · have hpos (i : H) : lineHit L (v + t • P i) = 0 := by
      simp [lineHit, L.add_mem_iff_right hv, L.smul_mem_iff ht, hp i]
    have hw : lineHit L v = 1 := by simp [lineHit, hv]
    simp [imbalance, translated, hneg, hpos, hw]
  have hw : lineHit L v = 0 := by simp [lineHit, hv]
  by_cases h : ∃ i, v + t • P i ∈ L
  · obtain ⟨i, hi⟩ := h
    have hpos (j : H) : lineHit L (v + t • P j) = if j = i then 1 else 0 := by
      by_cases he : j = i
      · simp [he, lineHit, hi]
      have hn : v + t • P j ∉ L := by
        intro hj
        apply hsep j i he
        apply (L.smul_mem_iff ht).mp
        rw [smul_sub]
        simpa using L.sub_mem hj hi
      simp [lineHit, hn, he]
    simp [imbalance, translated, hneg, hpos, hw, ite_mul]
  push Not at h
  have hpos (i : H) : lineHit L (v + t • P i) = 0 := by simp [lineHit, h i]
  simp [imbalance, translated, hneg, hpos, hw]

variable [Fintype V]

private theorem sum_lineHit (a : V) :
    ∑ v, (lineHit L (v + a) : ℂ) = (Nat.card L : ℂ) := by
  classical
  have he : ∑ v, (lineHit L (v + a) : ℂ) = ∑ v, (lineHit L v : ℂ) :=
    Equiv.sum_comp (Equiv.addRight a) (fun v => (lineHit L v : ℂ))
  rw [he, ← Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ L)]
  simp [lineHit, Nat.card_eq_fintype_card]

/-- The translated sum for one nonzero scalar parameter. -/
theorem sum_translate
    (hp : ∀ i, P i ∉ L) (hq : ∀ i, Q i ∈ L)
    (hsep : ∀ i j, i ≠ j → P i - P j ∉ L)
    {t : K} (ht : t ≠ 0) (f : ℤ → ℂ) :
    ∑ v, f (imbalance (lineHit L) (translated P Q t v)) =
      (Fintype.card V : ℂ) * f 0 + (Nat.card L : ℂ) *
        (f (-(Fintype.card H : ℤ)) - f 0 + Fintype.card H * (f 1 - f 0)) := by
  have he : ∑ v, (lineHit L v : ℂ) = (Nat.card L : ℂ) := by
    simpa only [add_zero] using sum_lineHit L 0
  simp_rw [summand L P Q hp hq hsep ht _ f]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, he, sum_comm (s := univ) (t := univ)]
  simp_rw [← sum_mul, sum_lineHit]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

variable [Fintype K]

/-- All scalings including zero. The statement works against every
complex test function of the signed number of hits. -/
theorem sum_translated
    (hp : ∀ i, P i ∉ L) (hq : ∀ i, Q i ∈ L)
    (hsep : ∀ i j, i ≠ j → P i - P j ∉ L) (f : ℤ → ℂ) :
    ∑ t : K, ∑ v, f (imbalance (lineHit L) (translated P Q t v)) =
      Fintype.card K * (Fintype.card V : ℂ) * f 0 +
        ((Fintype.card K : ℂ) - 1) * Nat.card L *
          (f (-(Fintype.card H : ℤ)) - f 0 + Fintype.card H * (f 1 - f 0)) := by
  classical
  rw [← add_sum_erase _ _ (mem_univ (0 : K))]
  have hz (v : V) : imbalance (lineHit L) (translated P Q (0 : K) v) = 0 := by
    simp [imbalance, translated]
  simp_rw [hz]
  rw [sum_congr (s₂ := univ.erase (0 : K)) rfl
    (fun t ht => sum_translate L P Q hp hq hsep (mem_erase.mp ht).1 f)]
  simp only [sum_const, card_univ, card_erase_of_mem (mem_univ _), nsmul_eq_mul]
  rw [Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance)]
  push_cast
  ring

end PhasePrices.Imaginary
