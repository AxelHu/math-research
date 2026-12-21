import Mathlib.Data.Int.Interval
import PairedEntropy.Information

/-! A scalar interval can be binned using its true width, including width zero. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


theorem floor_error (x y : ℝ) : |(⌊x⌋:ℝ)-⌊y⌋| ≤ 1+|x-y| := by
  have hx := Int.floor_le x
  have hy := Int.floor_le y
  have hx' := Int.lt_floor_add_one x
  have hy' := Int.lt_floor_add_one y
  exact abs_le.mpr ⟨by linarith only [hy,hx',neg_le_abs (x-y)],
    by linarith only [hx,hy',le_abs_self (x-y)]⟩

theorem equal_bin {x y B : ℝ} (hb : 0 ≤ B) (h : ⌊B*x⌋ = ⌊B*y⌋) : B*|x-y| ≤ 1 := by
  have hx := Int.floor_le (B*x)
  have hy := Int.floor_le (B*y)
  have hx' := Int.lt_floor_add_one (B*x)
  have hy' := Int.lt_floor_add_one (B*y)
  rw [h] at hx hx'
  rw [← abs_of_nonneg hb,← abs_mul,mul_sub]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem interval_card {R : ℝ} (hr : 0 ≤ R) :
    ((Icc ⌊-R⌋ ⌊R⌋).card:ℝ) ≤ 2*(1+R) := by
  have h : ⌊-R⌋ ≤ ⌊R⌋ := Int.floor_mono (by linarith)
  have h₀ : 0 ≤ ⌊R⌋ + 1 - ⌊-R⌋ := by omega
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg h₀]
  push_cast
  linarith only [Int.floor_le R, Int.lt_floor_add_one (-R)]

variable {I : Type*}

/-- Keep one most populated bin. Its width cost is paid exactly once. -/
theorem scalar_bin {S : Finset I} (hs : S.Nonempty) (f : I → ℝ)
    {B r : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ r) (hf : ∀ i ∈ S, |f i| ≤ r) :
    ∃ A : Finset I, A ⊆ S ∧ A.Nonempty ∧ (A.card:ℝ) * (2*(1+B*r)) ≥ S.card ∧
      ∀ i ∈ A, ∀ j ∈ A, B*|f i-f j| ≤ 1 := by
  let k (i : I) := ⌊B*f i⌋
  let t := S.image k
  let cell z := S.filter fun i => k i = z
  have hsub : t ⊆ Icc ⌊-(B*r)⌋ ⌊B*r⌋ := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hl := mul_le_mul_of_nonneg_left (hf i hi) hb
    rw [← abs_of_nonneg hb,←abs_mul,abs_of_nonneg hb] at hl
    exact mem_Icc.mpr ⟨Int.floor_mono (abs_le.mp hl).1,Int.floor_mono (abs_le.mp hl).2⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image t (fun j => (cell j).card) (hs.image k)
  refine ⟨cell z,filter_subset _ _,?_,?_,?_⟩
  · obtain ⟨i,hi,h⟩ := mem_image.mp hz
    exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  · have h₁ : S.card ≤ t.card*(cell z).card := by
      have h : Set.MapsTo k ↑S ↑t := fun i hi => mem_image_of_mem k hi
      exact (card_eq_sum_card_fiberwise h).le.trans
        ((sum_le_sum hmax).trans_eq (by rw [sum_const,smul_eq_mul]))
    have h₂ : (t.card:ℝ) ≤ 2*(1+B*r) :=
      (show (t.card:ℝ) ≤ (Icc ⌊-(B*r)⌋ ⌊B*r⌋).card by exact_mod_cast card_le_card hsub).trans
        (interval_card (mul_nonneg hb hr))
    rw [mul_comm]
    exact le_trans (by exact_mod_cast h₁) (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))
  · intro i hi j hj
    exact equal_bin hb ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

end PairedEntropy
