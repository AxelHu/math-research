import PrimeEntropy.Tail.Bounds

/-!
# Marginal gain from adding mass to a tail

For a single coordinate bounded by `r`, the gain at the lower bound `m`
on total mass is the change in the homogeneous entropy of a two-point
vector with second coordinate `m - r`. Its chord estimate follows from
the mixing inequality, including a starting coordinate of mass zero.
-/

noncomputable section
open Finset Real

namespace PrimeEntropy.Tail

/-- Certified gain per unit of added mass, with caps `r` and `d` on the
initial and added coordinate and lower bound `m` on initial total mass. -/
def marginal (m r d : ℝ) : ℝ :=
  if r < m ∧ 0 < d then
    (negMulLog (r + d) - negMulLog r - negMulLog (m + d) + negMulLog m) / d
  else 0

section Monotonicity

variable {α : Type*} [Fintype α] {W D A : α → ℝ}

theorem Φ_nonneg (hW : ∀ i, 0 ≤ W i) : 0 ≤ Φ W := by
  rcases (sum_nonneg (s := univ) (fun i _ => hW i)).eq_or_lt with h | h
  · simp [Φ, zero_of_sum_zero hW h.symm]
  have hcap := cap_le_Φ hW h (fun i => single_le_sum (fun j _ => hW j) (mem_univ i))
  simpa [div_self h.ne'] using hcap

/-- Adding a nonnegative vector cannot lower the homogeneous entropy. -/
theorem Φ_le_add (hW : ∀ i, 0 ≤ W i) (hD : ∀ i, 0 ≤ D i) :
    Φ W ≤ Φ (fun i => W i + D i) := by
  have h := J_nonneg hW hD zero_lt_one zero_lt_one
  have he : blend 1 1 W D = fun i => W i + D i := by funext i; simp [blend]
  rw [J, he, one_mul, one_mul] at h
  linarith only [h, Φ_nonneg hD]

/-- Coordinatewise monotonicity on nonnegative vectors. -/
theorem Φ_mono (hW : ∀ i, 0 ≤ W i) (h : ∀ i, W i ≤ A i) : Φ W ≤ Φ A := by
  have hh := Φ_le_add hW (D := fun i => A i - W i) (fun i => sub_nonneg.mpr (h i))
  simpa only [add_sub_cancel] using hh

end Monotonicity

private def pair (x y : ℝ) (i : Bool) : ℝ := if i then x else y

private theorem pair_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ i, 0 ≤ pair x y i := by
  intro i
  cases i
  · exact hy
  · exact hx

private theorem Φ_pair (x y : ℝ) :
    Φ (pair x y) = negMulLog x + negMulLog y - negMulLog (x + y) := by
  simp only [Φ, Fintype.sum_bool, pair, if_true, Bool.false_eq_true, if_false]

/-- The entropy increment of fixed length decreases with the base point. -/
private theorem decreasing_step {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 0 ≤ t) :
    negMulLog (y + t) - negMulLog y ≤ negMulLog (x + t) - negMulLog x := by
  have h := Φ_mono (pair_nonneg hx ht) (A := pair y t)
    (by intro i; cases i; exact le_rfl; exact hxy)
  rw [Φ_pair, Φ_pair] at h
  linarith only [h]

/-- The chord in the added mass at a fixed total-mass bound. -/
private theorem chord {m r t d : ℝ} (hr : 0 ≤ r) (hrm : r ≤ m)
    (ht : 0 ≤ t) (htd : t ≤ d) (hd : 0 < d) :
    (negMulLog (r + d) - negMulLog r - negMulLog (m + d) + negMulLog m) / d * t ≤
      negMulLog (r + t) - negMulLog r - (negMulLog (m + t) - negMulLog m) := by
  rcases ht.eq_or_lt with hz | hp
  · simp [← hz]
  rcases htd.eq_or_lt with he | hlt
  · rw [he, div_mul_cancel₀ _ hd.ne']
    exact le_of_eq (by ring)
  let θ := t / d
  have hθ : 0 < θ := div_pos hp hd
  have hk : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hd).mpr hlt)
  have hm := sub_nonneg.mpr hrm
  have h := J_nonneg (pair_nonneg hr hm) (pair_nonneg (add_nonneg hr hd.le) hm) hθ hk
  have he : blend θ (1 - θ) (pair r (m-r)) (pair (r+d) (m-r)) =
      pair (r+t) (m-r) := by
    funext i
    cases i
    · change (1-θ) * (m-r) + θ * (m-r) = m-r
      ring
    · change (1-θ) * r + θ * (r+d) = r+t
      calc
        _ = r + θ * d := by ring
        _ = _ := by rw [show θ * d = t from div_mul_cancel₀ _ hd.ne']
  rw [J, he, Φ_pair, Φ_pair, Φ_pair, add_sub_cancel,
    show r + t + (m-r) = m+t by ring, show r + d + (m-r) = m+d by ring] at h
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [h]

private theorem marginal_step {m r d w t M : ℝ} (hm : 0 ≤ m) (hM : m ≤ M)
    (hw : 0 ≤ w) (hwM : w ≤ M) (hwr : w ≤ r) (ht : 0 ≤ t) (htd : t ≤ d) :
    marginal m r d * t ≤
      negMulLog (w + t) - negMulLog w - (negMulLog (M + t) - negMulLog M) := by
  unfold marginal
  split
  next h =>
    exact (chord (hw.trans hwr) h.1.le ht htd h.2).trans
      (sub_le_sub (decreasing_step hw hwr ht) (decreasing_step hm hM ht))
  next =>
    rw [zero_mul]
    exact sub_nonneg.mpr (decreasing_step hw hwM ht)

/-- Paying every increment in the total-mass term at the original base
is an upper bound for the change of that term. -/
private theorem total_step {α : Type*} {D : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hD : ∀ i, 0 ≤ D i) (s : Finset α) :
    negMulLog (M + ∑ i ∈ s, D i) - negMulLog M ≤
      ∑ i ∈ s, (negMulLog (M + D i) - negMulLog M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : M ≤ M + ∑ j ∈ s, D j := le_add_of_nonneg_right (sum_nonneg fun j _ => hD j)
    have h := decreasing_step hM hs (hD i)
    rw [sum_insert hi, sum_insert hi, add_comm (D i), ← add_assoc]
    linarith only [h, ih]

/-- Certified marginal gain from simultaneous additions to any finite tail.
No relation between the caps `r i` and the lower bound `m` is required. -/
theorem Φ_add_lower {α : Type*} [Fintype α] {W D r d : α → ℝ} {m : ℝ}
    (hW : ∀ i, 0 ≤ W i) (hD : ∀ i, 0 ≤ D i) (hm : 0 ≤ m) (hM : m ≤ ∑ i, W i)
    (hr : ∀ i, W i ≤ r i) (hd : ∀ i, D i ≤ d i) :
    Φ W + (∑ i, marginal m (r i) (d i) * D i) ≤ Φ (fun i => W i + D i) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    marginal_step hm hM (hW i) (single_le_sum (fun j _ => hW j) (mem_univ i))
      (hr i) (hD i) (hd i)
  rw [sum_sub_distrib, sum_sub_distrib] at h
  rw [Φ, Φ, sum_add_distrib]
  linarith only [h, total_step (hm.trans hM) hD univ]

end PrimeEntropy.Tail
