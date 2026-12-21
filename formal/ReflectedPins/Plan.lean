import ReflectedPins.PatchCost

/-! Constants in the one-step shear. The entire loss is linear in length plus a multiple of the row error. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

structure Plan (p r : ℕ) (q ρ : ℝ) where
  δ : ℝ
  H : ℕ
  J : ℕ
  pos : 0 < δ
  small : δ*((p+1:ℕ):ℝ) ≤ 1
  enough : (r:ℝ)-1+(p+3)*δ < q
  bulk : ρ ≤ r-q
  unit : ρ ≤ 1
  count : 1 ≤ δ^2*H
  height : 2 < J*(δ*(δ^2)^2/((3*H:ℕ):ℝ))

namespace Plan

variable {p r : ℕ} {q ρ ε : ℝ} (A : Plan p r q ρ)

def width := (3*A.H)^A.J
def constant := (A.width:ℝ)*(1+8/A.δ^4)
def cost (n : ℕ) (E : ℝ) := patchCost p A.δ*n+(A.constant+3)*E

theorem tiny : A.δ ≤ 1 := by
  have h := A.small
  push_cast at h
  linarith only [h,mul_nonneg A.pos.le (Nat.cast_nonneg (α:=ℝ) p)]

theorem count_pos : 0 < A.H := by
  apply (Nat.cast_pos (α:=ℝ)).mp
  exact pos_of_mul_pos_right (zero_lt_one.trans_le A.count) (sq_nonneg _)

theorem width_pos : 0 < A.width := pow_pos (Nat.mul_pos (by decide) A.count_pos) _

theorem constant_lower : (A.width:ℝ) ≤ A.constant := by
  have hd := A.pos
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (by positivity))

theorem linear_pos : 0 < patchCost p A.δ := by
  unfold patchCost
  have h := A.pos
  positivity

theorem constant_pos : 0 < A.constant := (Nat.cast_pos.mpr A.width_pos).trans_le A.constant_lower

theorem exists_plan (hr : (r:ℝ)-1 < q) (hb : ρ ≤ r-q) (hu : ρ ≤ 1)
    (he : 0 < ε) (p : ℕ) :
    ∃ A : Plan p r q ρ, patchCost p A.δ < ε := by
  let δ := min (1/((p:ℝ)+1))
    (min ((q-(r-1))/(2*(p+3))) (ε/(2*(10+10*p))))
  have hd : 0 < δ := lt_min (by positivity)
    (lt_min (div_pos (sub_pos.mpr hr) (by positivity)) (by positivity))
  have hs : δ*((p+1:ℕ):ℝ) ≤ 1 := by
    push_cast
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₁ : δ ≤ (q-(r-1))/(2*(p+3)) := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ ε/(2*(10+10*p)) := (min_le_right _ _).trans (min_le_right _ _)
  have hr' : (r:ℝ)-1+(p+3)*δ < q := by
    linarith only [hr,(le_div_iff₀ (by positivity)).mp h₁]
  obtain ⟨H,hH⟩ := exists_nat_gt (1/δ^2)
  have h₃ : 1 ≤ δ^2*H := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (pow_pos hd 2)).mp hH).le
  have hp : 0 < (H:ℝ) := pos_of_mul_pos_right (zero_lt_one.trans_le h₃) (sq_nonneg _)
  have h₄ : 0 < δ*(δ^2)^2/((3*H:ℕ):ℝ) := by push_cast; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/(δ*(δ^2)^2/((3*H:ℕ):ℝ)))
  refine ⟨⟨δ,H,J,hd,hs,hr',hb,hu,h₃,(div_lt_iff₀ h₄).mp hJ⟩,?_⟩
  change (10+10*p)*δ < ε
  linarith only [he,(le_div_iff₀ (by positivity)).mp h₂]

end Plan

end Shear

end ReflectedPins
