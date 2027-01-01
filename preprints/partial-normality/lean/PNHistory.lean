import PNPaths

/-! # A finite cover by the last integer of a weighted history -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

namespace Noise

variable {b : ℕ} (D : Noise b)

/-- A history need not correspond to a point. The weight of some valid
history must dominate the adjacent-factor product at each point. -/
structure History (p n : ℕ) where
  index : Type
  paths : Finset index
  last : index → ℤ
  cost : index → ℝ
  nn : ∀ i, 0 ≤ cost i
  total : ∑ i ∈ paths, cost i = 2 * D.growth p ^ n
  covers : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ i ∈ paths,
    last i = center ((b:ℝ)^n*x) ∧ D.score p n x ≤ cost i

def root (p : ℕ) : D.History p 0 where
  index := ℕ
  paths := range 2
  last i := i
  cost _ := 1
  nn _ := zero_le_one
  total := by simp
  covers x hx hx' := by
    rcases center_root hx hx' with hz | hz
    · exact ⟨0,by simp,by simp [hz],D.score_zero p x⟩
    · exact ⟨1,by simp,by simp [hz],D.score_zero p x⟩

def extend (hb : 1 < b) (p n : ℕ) (T : D.History p n) : D.History p (n+1) where
  index := T.index × ℕ
  paths := T.paths ×ˢ range (2*b+3)
  last i := (b:ℤ)*T.last i.1 + offset b i.2
  cost i := T.cost i.1 * D.weight p (offset b i.2)
  nn i := mul_nonneg (T.nn _) (D.weight_nn p _)
  total := by
    rw [sum_product, ← sum_mul_sum T.paths (range (2*b+3)) T.cost
      (fun j => D.weight p (offset b j)), T.total, D.weight_sum p, pow_succ,mul_assoc]
  covers x hx hx' := by
    obtain ⟨i,hi,hl,hc⟩ := T.covers x hx hx'
    obtain ⟨j,hj,hoff⟩ := step_index b ((b:ℝ)^n*x)
    have he : offset b j =
        center ((b:ℝ)^(n+1)*x) - (b:ℤ)*center ((b:ℝ)^n*x) := by
      rw [pow_succ',mul_assoc,hoff]
    refine ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_,?_⟩
    · change (b:ℤ)*T.last i + offset b j = _
      rw [hl,he,add_comm,sub_add_cancel]
    · change D.score p (n+1) x ≤ T.cost i * D.weight p (offset b j)
      rw [he]
      exact (D.score_step hb p n x).trans (mul_le_mul_of_nonneg_right hc (D.weight_nn _ _))

def history (hb : 1 < b) (p : ℕ) : (n : ℕ) → D.History p n
  | 0 => D.root p
  | n+1 => D.extend hb p n (history hb p n)

end Noise

end Normality
