import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A direct obstruction for priority laws. The alternating sum over the
supersets of a fixed set recovers exactly one tail event. Neither a
uniform comparison law nor independence between different levels is
needed. A tail of size r is recorded at the index r.
-/
noncomputable section
namespace PriorityCosts
open Finset

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

def alt (I : Finset ι) (f : Finset ι → ℝ) :=
  ∑ B ∈ Iᶜ.powerset, (-1 : ℝ)^B.card * f (I ∪ B)

theorem alt_constant (I : Finset ι) (h : Iᶜ.Nonempty) (x : ℝ) :
    alt I (fun _ => x) = 0 := by
  have hs : ∑ B ∈ Iᶜ.powerset, (-1 : ℝ)^B.card = 0 := by
    exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty h
  rw [alt, ← sum_mul, hs, zero_mul]

theorem alt_subset (I U : Finset ι) :
    alt I (fun S => if S ⊆ U then 1 else 0) = if I = U then 1 else 0 := by
  by_cases h : I ⊆ U
  · have hs : I = U ↔ U \ I = ∅ :=
      ⟨by rintro rfl; simp, fun e => Subset.antisymm h (sdiff_eq_empty_iff_subset.mp e)⟩
    have he : Iᶜ.powerset.filter (fun B => I ∪ B ⊆ U) = (U \ I).powerset := by
      ext B
      rw [mem_filter, mem_powerset, mem_powerset]
      constructor
      · rintro ⟨hB,hU⟩ i hi
        exact mem_sdiff.mpr ⟨hU (mem_union_right _ hi), mem_compl.mp (hB hi)⟩
      intro hB
      exact ⟨fun _ hi => mem_compl.mpr (mem_sdiff.mp (hB hi)).2,
        union_subset h (hB.trans sdiff_subset)⟩
    unfold alt
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, he]
    simp only [hs]
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := U \ I))
  · have hn : I ≠ U := by rintro rfl; exact h Subset.rfl
    rw [if_neg hn]
    apply sum_eq_zero
    intro B _
    have h' : ¬ I ∪ B ⊆ U := fun e => h (Subset.trans subset_union_left e)
    simp [h']

theorem alt_sub (I : Finset ι) (f g : Finset ι → ℝ) :
    alt I (fun S => f S - g S) = alt I f - alt I g := by
  simp only [alt, mul_sub, sum_sub_distrib]

theorem alt_add (I : Finset ι) (f g : Finset ι → ℝ) :
    alt I (fun S => f S + g S) = alt I f + alt I g := by
  simp only [alt, mul_add, sum_add_distrib]

theorem alt_mul (I : Finset ι) (x : ℝ) (f : Finset ι → ℝ) :
    alt I (fun S => x * f S) = x * alt I f := by
  simp only [alt, mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem alt_sum (I : Finset ι) (s : Finset Ω) (f : Ω → Finset ι → ℝ) :
    alt I (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, alt I (f i) := by
  simp only [alt, mul_sum]
  rw [sum_comm]

/-- The first-hit score, written as successive drops. -/
def score (n : ℕ) (b : ℝ) (d : ℕ → ℝ) (T : ℕ → Finset ι) (S : Finset ι) :=
  b - ∑ r ∈ range n, d r * (if S ⊆ T r then 1 else 0)

theorem isolate {n : ℕ} (I : Finset ι) (hn : I.card < n) (hi : Iᶜ.Nonempty)
    (b : ℝ) (d : ℕ → ℝ) (T : ℕ → Finset ι) (ht : ∀ r < n, (T r).card = r) :
    alt I (score n b d T) = -d I.card * (if I = T I.card then 1 else 0) := by
  unfold score
  rw [alt_sub, alt_constant I hi, alt_sum, zero_sub, neg_mul]
  congr 1
  simp_rw [alt_mul,alt_subset]
  apply sum_eq_single_of_mem I.card (mem_range.mpr hn)
  intro r hr ne
  have hx : I ≠ T r := by
    intro e
    exact ne ((ht r (mem_range.mp hr)).symm.trans (congrArg card e.symm))
  rw [if_neg hx, mul_zero]

end PriorityCosts
