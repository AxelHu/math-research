import ExposureLength.FloorChoice

/-! The two-row breakpoint in the count is exact. For a family of
size at least two, the excess over two only multiplies the rank
visible to the bounded forms and the zero-face directions. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

def rawBudget (d v u n e m : ℕ) :=
  max 1 (if m ≤ 1 then d + v - (2 * u + e)
         else m * (n + v - u) + (d - v - n) - e)

theorem many_rows {d v u n e m c w a b : ℕ} (hm : 2 ≤ m) (hcd : c ≤ d)
    (hu : u ≤ w) (hn : v + n ≤ d) (hg : d + w ≤ c + v + n)
    (ha : a ≤ m * (d - c)) (hb : b + 2 * u + e ≤ c + w) :
    a + b + e ≤ m * (n + v - u) + (d - v - n) := by
  have hle : d - c ≤ n + v - u := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hmul := Nat.mul_le_mul_left k hle
  rw [Nat.add_mul] at ha ⊢
  omega

theorem raw_price {d v u n e m c w a b : ℕ} (hcd : c ≤ d)
    (hu : u ≤ w) (hw : w ≤ v) (hn : v + n ≤ d) (hg : d + w ≤ c + v + n)
    (ha : a ≤ m * (d - c)) (hb : b + 2 * u + e ≤ c + w) :
    a + b ≤ rawBudget d v u n e m := by
  refine le_max_of_le_right ?_
  split
  · rename_i hm
    have hs := ha.trans (Nat.mul_le_mul_right (d - c) hm)
    rw [one_mul] at hs
    omega
  rename_i hm
  have hs := many_rows (show 2 ≤ m by omega) hcd hu hn hg ha hb
  omega

theorem raw_positive (d v u n e m : ℕ) : 1 ≤ rawBudget d v u n e m := le_max_left _ _

def activeBudget (K : Set E) (R : E → ℝ) (m : ℕ) :=
  rawBudget (finrank ℝ E) (finrank ℝ (flatSpace K R))
    (finrank ℝ (Submodule.span ℝ (zeros K R))) (finrank ℝ (controlledNormals K R))
    (deficit K R) m

end TangentChains.Minorants
