import BoundedRemainder.Local

/-!
A quantitative version of the large-shift information estimate.
All entropies refer to actual finite word laws. The initial and
transformed full words have the same law. No coprimality is assumed
for the shared part p₁.
-/

noncomputable section

namespace BoundedRemainder

open Finset

def low (x : ℝ) : ℝ := if x ≤ 1 / 2 then 1 else 0

def rises (x y : ℝ) : Bool := decide (x ≤ 1 / 2 ∧ 1 / 2 < y)

theorem pointwise {x y : ℝ} (h₁ : 0 ≤ x ∧ x ≤ 1) (h₂ : 0 ≤ y ∧ y ≤ 1) :
    |x-y| ≤ impurity x + impurity y + 2 * (if rises x y then 1 else 0) +
      low y - low x := by
  unfold rises low impurity
  simp only [decide_eq_true_eq]
  by_cases hx : x ≤ 1/2 <;> by_cases hy : y ≤ 1/2
  · rw [min_eq_left (by linarith : x ≤ 1-x), min_eq_left (by linarith : y ≤ 1-y)]
    rw [if_pos hx, if_pos hy, if_neg (show ¬ (x ≤ 1/2 ∧ 1/2 < y) from fun e => (not_lt.mpr hy) e.2)]
    rw [abs_le]
    constructor <;> linarith
  · rw [min_eq_left (by linarith : x ≤ 1-x), min_eq_right (by linarith : 1-y ≤ y)]
    rw [if_pos hx, if_neg hy, if_pos (show x ≤ 1/2 ∧ 1/2 < y from ⟨hx, lt_of_not_ge hy⟩)]
    rw [abs_le]
    constructor <;> linarith
  · rw [min_eq_right (by linarith : 1-x ≤ x), min_eq_left (by linarith : y ≤ 1-y)]
    rw [if_neg hx, if_pos hy, if_neg (show ¬ (x ≤ 1/2 ∧ 1/2 < y) from fun e => hx e.1)]
    rw [abs_le]
    constructor <;> linarith
  · rw [min_eq_right (by linarith : 1-x ≤ x), min_eq_right (by linarith : 1-y ≤ y)]
    rw [if_neg hx, if_neg hy, if_neg (show ¬ (x ≤ 1/2 ∧ 1/2 < y) from fun e => hx e.1)]
    rw [abs_le]
    constructor <;> linarith

variable {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}

theorem sum_discrepancy (hw : ∀ x ∈ s, 0 < w x) (c c' : Ω → ℝ)
    (h₁ : ∀ x ∈ s, 0 ≤ c x ∧ c x ≤ 1)
    (h₂ : ∀ x ∈ s, 0 ≤ c' x ∧ c' x ≤ 1)
    (hl : (∑ x ∈ s, w x * low (c x)) = ∑ x ∈ s, w x * low (c' x)) :
    let V := fun x => rises (c x) (c' x)
    (∑ x ∈ s, w x * |c x-c' x|) ≤
      defect s w c + defect s w c' + 2 * mass (cell s V true) w := by
  let V := fun x => rises (c x) (c' x)
  have h := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (pointwise (h₁ x hx) (h₂ x hx)) (hw x hx).le
  have hs : ∑ x ∈ s, w x * (2 * (if V x then 1 else 0)) =
      2 * mass (cell s V true) w := by
    rw [mass, cell, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split <;> ring
  change (∑ x ∈ s, w x * |c x-c' x|) ≤
    defect s w c + defect s w c' + 2 * mass (cell s V true) w
  simp only [mul_sub, mul_add, sum_add_distrib, sum_sub_distrib] at h
  rw [hl, add_sub_cancel_right, hs] at h
  exact h

theorem stability (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1)
    {p₀ p₁ q m j : ℕ} (h₀ : 1 < p₀) (h₁ : 0 < p₁)
    (hc : Nat.Coprime p₀ q) (hm : 0 < m)
    {R R' : Ω → ℕ} (Z : Ω → ℕ) (hr : ∀ x ∈ s, R x < (p₀*p₁)^m)
    (h : ∀ x ∈ s, R' x ≡ q^j*R x + Z x [MOD (p₀*p₁)^m])
    (hstat : SameLaw s w R R') :
    let K := Real.log (((p₀*p₁)^m : ℕ):ℝ)
    let L := (m:ℝ) * Real.log p₀
    let c := localInfo s w R K
    let c' := localInfo s w R' K
    L * (∑ x ∈ s, w x * |c x-c' x|) ≤
      2 * ((L + 2*K) * defect s w c + info s w R Z + Real.log 2 + 1) := by
  let K := Real.log (((p₀*p₁)^m : ℕ):ℝ)
  let L := (m:ℝ) * Real.log p₀
  let c := localInfo s w R K
  let c' := localInfo s w R' K
  let V (x : Ω) := rises (c x) (c' x)
  let t := cell s V true
  have hp : 1 < p₀*p₁ := h₀.trans_le (Nat.le_mul_of_pos_right _ h₁)
  have hK : 0 < K := Real.log_pos (by exact_mod_cast one_lt_pow₀ hp hm.ne')
  have hL : 0 < L := mul_pos (by exact_mod_cast hm) (Real.log_pos (by exact_mod_cast h₀))
  have ht : t ⊆ s := cell_sub _ _ _
  have hv : ∀ x ∈ t, c x ≤ 1 / 2 ∧ 1 / 2 < c' x := by
    intro x hx
    exact of_decide_eq_true (mem_filter.mp hx).2
  have ha := low_info_cost hw hn (R := R) hK ht (fun x hx => (hv x hx).1)
  have hb := high_info_cost hw hn (R := R') hK ht (fun x hx => (hv x hx).2)
  have htr := mismatch hw R R' Z h₀ h₁ hc hr h V ha hb
  have he : defect s w c = defect s w c' := hstat.local_stat K impurity
  have ht' := sum_discrepancy hw c c'
    (fun _ hx => local_range hw hn R hK hx)
    (fun _ hx => local_range hw hn R' hK hx) (hstat.local_stat K low)
  change mass t w * L ≤ K * defect s w c + 1 + K * defect s w c' +
    info s w R Z + mass s w * Real.log 2 at htr
  rw [hn, ← he] at htr
  change (∑ x ∈ s, w x * |c x-c' x|) ≤
    defect s w c + defect s w c' + 2 * mass t w at ht'
  rw [← he] at ht'
  change L * (∑ x ∈ s, w x * |c x-c' x|) ≤
    2 * ((L + 2*K) * defect s w c + info s w R Z + Real.log 2 + 1)
  linarith [mul_le_mul_of_nonneg_left ht' hL.le]

end BoundedRemainder
