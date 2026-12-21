import EntropySlopes.ProjectionProfile
import Mathlib.Tactic.LinearCombination

/-!
# Combining the disjoint pieces within a single mass range

Only levels at most the last observation are required to satisfy the cap.
The growth of the bound in the range index is quadratic before the
geometric weight is applied.
-/

open Finset

noncomputable section

namespace EntropySlopes

/-- A common linear majorant for the profile and projection errors. -/
def budget (d K : ℕ) : ℝ := ((K:ℝ) + 1) * ((d:ℝ) + 700)

theorem budget_ge_one (d K k : ℕ) : 1 ≤ budget d K * ((k:ℝ)+1) := by
  unfold budget
  apply one_le_mul_of_one_le_of_one_le _ (by simp)
  exact one_le_mul_of_one_le_of_one_le (by simp) (by linarith [(Nat.cast_nonneg (α := ℝ) d)])

theorem group_coefficient (d K k : ℕ) {δ : ℝ} (hδ : δ ≤ 1) :
    ((K * (d + (loss k+loss k) + 1) : ℕ) : ℝ) *
      (4 * ((d+4*loss k : ℕ) + (K * (d + (loss k+loss k) + 1) : ℕ)) + 8 + 2*δ) ≤
      18 * (budget d K * ((k:ℝ)+1))^2 := by
  let B := budget d K * ((k:ℝ)+1)
  let E : ℝ := ((K * (d + (loss k+loss k) + 1) : ℕ) : ℝ)
  let U : ℝ := ((d+4*loss k : ℕ) : ℝ)
  have hB : 1 ≤ B := budget_ge_one d K k
  have hD : ((d + (loss k+loss k) + 1 : ℕ) : ℝ) ≤ (d+700:ℝ) * (k+1) := by
    unfold loss
    push_cast
    linarith [show 0 ≤ (d:ℝ)*k by positivity, Nat.cast_nonneg (α := ℝ) k]
  have hE : E ≤ B := by
    unfold E B budget
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by simp : (K:ℝ) ≤ K+1) hD (by positivity) (by positivity)
  have hU : U ≤ B := by
    unfold U B budget
    rw [mul_assoc]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by simp : (1:ℝ) ≤ K+1))
    unfold loss
    push_cast
    linarith [show 0 ≤ (d:ℝ)*k by positivity, Nat.cast_nonneg (α := ℝ) k]
  change E * (4 * (U + E) + 8 + 2*δ) ≤ 18 * B^2
  have he0 : 0 ≤ E := by unfold E; positivity
  calc
    _ ≤ E * (18 * B) := mul_le_mul_of_nonneg_left (by linarith) he0
    _ ≤ B * (18 * B) := mul_le_mul_of_nonneg_right hE (by linarith)
    _ = _ := by ring

variable {α G : Type*} [DecidableEq α] [Fintype α] [AddCommGroup G] [DecidableEq G]
variable {f : ℕ → α → G} {μ : α → ℝ} {d K N k : ℕ}
variable {s δ C p : ℝ}

theorem group_count (hμ : ∀ x, 0 ≤ μ x) (hp : 0 < p) (hC : 0 < C)
    (hcap : ∀ i ≤ N, Cap μ (f i) (scale s C i))
    (hcarry : ∀ i j, i ≤ j → Carries (f j) (f i) (2^d))
    (hprofile : ProjectionProfile f d K)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ)
    (T : Finset ℕ) (hT : ∀ i ∈ T, i ≤ N)
    (F : ℕ → Finset α)
    (hF : ∀ i ∈ T, p * 2^k / 2 < mass μ (F i) ∧
      mass μ (F i) ≤ p * 2^k ∧ Packed μ (f i) (scale s C i) (p*2^k) (loss k) (F i)) :
    δ * p * T.card ≤ 74 * mass μ univ * (budget d K)^2 * (((k:ℝ)+1)^2 * (1/2:ℝ)^k) := by
  let B := budget d K * ((k:ℝ)+1)
  have hB : 1 ≤ B := budget_ge_one d K k
  have hw : 0 < p*2^k := by positivity
  have h (i : ℕ) (hi : i ∈ T) :
      δ * (∑ j ∈ T with j < i, mass μ (F i ∩ F j)) ≤ 18 * B^2 * mass μ (F i) := by
    apply (hF i hi).2.2.sum_bound
    intro P hP
    have hsub : (T.filter fun j => j < i) ⊆ range i :=
      fun j hj => mem_range.mpr (mem_filter.mp hj).2
    have hcoarse (j : ℕ) (hj : j ∈ T.filter fun j => j < i) :
        (((F j).image (f j)).card : ℝ) ≤ 2^(loss k+loss k) * (p*2^k * scale s C j) := by
      obtain ⟨_,hW,hpack⟩ := hF j (mem_filter.mp hj).1
      have hsc := (scale_pos s hC j).le
      exact (hpack.cover hsc).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hsc) (by positivity))
    have hlocal : ∀ j ≤ i, Cap μ (f j) (scale s C j) := fun j hj => hcap j (hj.trans (hT i hi))
    apply (hP.earlier hμ hw hC hlocal hcarry hprofile hδ.le hg _ hsub F hcoarse).trans
    exact mul_le_mul_of_nonneg_right (group_coefficient d K k hd) (mass_nonneg hμ _)
  have hpack := pack_earlier hμ T F hδ (by positivity : 0 ≤ 18*B^2)
    (half_pos hw) (fun i hi => (hF i hi).1.le) h
  have hc : δ + 2*(18*B^2) ≤ 37 * B^2 := by nlinarith
  have hraw := hpack.trans (mul_le_mul_of_nonneg_left hc (mass_nonneg hμ _))
  have hpow : (2:ℝ)^k * (1/2:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = δ * (T.card * (p * 2^k / 2)) * (2*(1/2:ℝ)^k) := by
      linear_combination -δ*p*T.card * hpow
    _ ≤ mass μ univ * (37*B^2) * (2*(1/2:ℝ)^k) :=
      mul_le_mul_of_nonneg_right hraw (by positivity)
    _ = _ := by unfold B; ring

end EntropySlopes
