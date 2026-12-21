import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Ring.Hom.Defs

/-!
# A common annihilator over the original domain

The final algebraic step of Section 6 of paper 317. The rows may be indexed by an
arbitrary type. Fraction-free elimination on the finite column set works on all
rows simultaneously, without choosing a basis of their span.
-/

namespace ProfileRigidity

variable {R S ι κ : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

/-- If the images of the rows have a common nonzero annihilator on a finite
set of columns, then so do the original rows. Nonvanishing is required on the
selected set itself. The ambient column type need not be finite. -/
theorem descendCommonKernelOn (φ : R →+* S) (hφ : Function.Injective φ)
    (A : κ → ι → R) (I : Finset ι) (b : ι → S)
    (hb : ∃ i ∈ I, b i ≠ 0)
    (hA : ∀ r, ∑ i ∈ I, φ (A r i) * b i = 0) :
    ∃ d : ι → R, (∃ i ∈ I, d i ≠ 0) ∧ ∀ r, ∑ i ∈ I, A r i * d i = 0 := by
  classical
  induction I using Finset.strongInductionOn generalizing A b with
  | _ I ih =>
    by_cases pivot : ∃ r, ∃ p ∈ I, A r p ≠ 0
    · obtain ⟨r₀, p, hp, ha⟩ := pivot
      let a := A r₀ p
      let J := I.erase p
      let A' (r : κ) (i : ι) := a * A r i - A r p * A r₀ i
      -- The original annihilator cannot be supported just on the pivot.
      have hb' : ∃ i ∈ J, b i ≠ 0 := by
        by_contra h
        have hz (i : ι) (hi : i ∈ J) : b i = 0 := by
          by_contra hn
          exact h ⟨i, hi, hn⟩
        have hpiv := hA r₀
        rw [← Finset.sum_erase_add _ _ hp,
          Finset.sum_eq_zero (fun i hi => by rw [hz i hi, mul_zero]), zero_add] at hpiv
        have hφa : φ (A r₀ p) ≠ 0 := fun e => ha (hφ (e.trans (map_zero φ).symm))
        have hbp := (mul_eq_zero.mp hpiv).resolve_left hφa
        obtain ⟨i, hi, hn⟩ := hb
        by_cases e : i = p
        · exact hn (e.symm ▸ hbp)
        · exact hn (hz i (Finset.mem_erase.mpr ⟨e, hi⟩))
      have hA' (r : κ) : ∑ i ∈ J, φ (A' r i) * b i = 0 := by
        have hzero : A' r p = 0 := sub_eq_zero.mpr (mul_comm a (A r p))
        have hfull : ∑ i ∈ I, φ (A' r i) * b i = 0 := by
          simp only [A', map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hA, mul_zero, sub_self]
        rw [← Finset.sum_erase_add _ _ hp, hzero, map_zero, zero_mul, add_zero] at hfull
        exact hfull
      obtain ⟨c, ⟨j, hj, hcj⟩, hc⟩ := ih J (Finset.erase_ssubset hp) A' b hb' hA'
      -- Multiply by the pivot to lift back without division.
      let d (i : ι) := if i = p then -(∑ k ∈ J, A r₀ k * c k) else a * c i
      refine ⟨d, ⟨j, (Finset.mem_erase.mp hj).2, ?_⟩, ?_⟩
      · rw [show d j = a * c j from if_neg (Finset.mem_erase.mp hj).1]
        exact mul_ne_zero ha hcj
      intro r
      have hrest : ∑ i ∈ J, A r i * d i = ∑ i ∈ J, A r i * (a * c i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show d i = a * c i from if_neg (Finset.mem_erase.mp hi).1]
      rw [← Finset.sum_erase_add _ _ hp, hrest,
        show d p = -(∑ i ∈ J, A r₀ i * c i) from if_pos rfl,
        mul_neg, ← sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl ?_) (hc r)
      intro i _
      dsimp [A']
      rw [sub_mul, mul_assoc, mul_assoc, mul_left_comm (A r i) a]
    · obtain ⟨p, hp, _⟩ := hb
      refine ⟨fun _ => 1, ⟨p, hp, one_ne_zero⟩, fun r => Finset.sum_eq_zero ?_⟩
      intro i hi
      have hz : A r i = 0 := by
        by_contra hn
        exact pivot ⟨r, i, hi, hn⟩
      rw [hz, zero_mul]

/-- Full-column form. The hypothesis on `b` already forces a nonempty column
type. There is no finiteness or nonemptiness hypothesis on the row type. -/
theorem descendCommonKernel [Fintype ι] (φ : R →+* S) (hφ : Function.Injective φ)
    (A : κ → ι → R) (b : ι → S) (hb : b ≠ 0)
    (hA : ∀ r, ∑ i, φ (A r i) * b i = 0) :
    ∃ d : ι → R, d ≠ 0 ∧ ∀ r, ∑ i, A r i * d i = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  obtain ⟨d, ⟨j, _, hj⟩, hd⟩ := descendCommonKernelOn φ hφ A Finset.univ b
    ⟨i, Finset.mem_univ i, hi⟩ hA
  exact ⟨d, Function.ne_iff.mpr ⟨j, hj⟩, hd⟩

end ProfileRigidity
