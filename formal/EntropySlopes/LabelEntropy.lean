import EntropySlopes.CellSizes

/-!
# Entropy of the image of the uniform law

We use binary Shannon entropy, regrouped by fibres. All sums in this
file are finite. The lower estimate uses the carry count, rather than
a separate entropy theorem for each possible conditioning.
-/

open Finset Real

noncomputable section

namespace EntropySlopes

variable {α G : Type*} [DecidableEq G]

def multiplicity (D : Finset α) (g : α → G) (y : G) : ℝ :=
  ((D.filter fun x => g x = y).card : ℝ)

def labelEntropy (D : Finset α) (g : α → G) :=
  (∑ y ∈ D.image g, multiplicity D g y * logb 2 (D.card / multiplicity D g y))
    / (D.card : ℝ)

theorem multiplicity_pos {D : Finset α} {g : α → G} {y : G}
    (hy : y ∈ D.image g) : 0 < multiplicity D g y := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

theorem multiplicity_sum (D : Finset α) (g : α → G) :
    ∑ y ∈ D.image g, multiplicity D g y = (D.card : ℝ) := by
  unfold multiplicity
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise
    (show Set.MapsTo g (↑D) (↑(D.image g)) from fun _ hi => mem_image_of_mem _ hi)).symm

private theorem entropy_tangent {N M x : ℝ}
    (hn : 0 < N) (hm : 0 < M) (hx : 0 < x) :
    x * logb 2 (N/x) ≤ x * logb 2 M + (N/M - x) / Real.log 2 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < N/x/M by positivity)) hx.le
  rw [Real.log_div (by positivity) hm.ne'] at h
  rw [Real.logb, Real.logb]
  have he : x * (N/x/M - 1) = N/M - x := by field_simp
  rw [he] at h
  apply le_of_mul_le_mul_right _ h₂
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ h₂.ne', mul_assoc,
    div_mul_cancel₀ _ h₂.ne', div_mul_cancel₀ _ h₂.ne']
  linarith

theorem labelEntropy_upper {D : Finset α} (hd : D.Nonempty) (g : α → G) :
    labelEntropy D g ≤ logCount D g := by
  have hn : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hd)
  have hm : 0 < ((D.image g).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hd.image g))
  rw [labelEntropy, div_le_iff₀ hn, logCount]
  apply (sum_le_sum (fun _ hy => entropy_tangent hn hm (multiplicity_pos hy))).trans_eq
  rw [sum_add_distrib, ← sum_mul, multiplicity_sum]
  have hz : (∑ x ∈ D.image g,
      ((D.card:ℝ)/(D.image g).card - multiplicity D g x) / Real.log 2) = 0 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, multiplicity_sum]
    field_simp
    ring
  rw [hz, add_zero, mul_comm]

theorem labelEntropy_lower {D : Finset α} (hd : D.Nonempty) (g : α → G)
    {a : ℕ} (h : ∀ y ∈ D.image g, (D.image g).card * multiplicity D g y ≤
                                      2^a * D.card) :
    logCount D g - a ≤ labelEntropy D g := by
  have hn : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hd)
  have hm : 0 < ((D.image g).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hd.image g))
  have hlow (y : G) (hy : y ∈ D.image g) :
      logCount D g - a ≤ logb 2 (D.card / multiplicity D g y) := by
    have hp := multiplicity_pos hy
    rw [logCount, ← log_power_two a, ← Real.logb_div hm.ne' (by positivity),
      Real.logb_le_logb (by norm_num) (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) hp, mul_comm (D.card : ℝ)]
    exact h y hy
  rw [labelEntropy, le_div_iff₀ hn, mul_comm]
  have he := sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left (hlow y hy)
    (multiplicity_pos hy).le)
  rw [← sum_mul, multiplicity_sum] at he
  exact he

variable [AddCommGroup G]

theorem labelEntropy_of_differences {D : Finset G} (hd : D.Nonempty)
    {g : G → G} {d r : ℕ}
    (hc : Carries id g (2^d))
    (hD : ((differences D).card : ℝ) ≤ 2^r * D.card) :
    |logCount D g - labelEntropy D g| ≤ (d+r:ℕ) := by
  have hh : logCount D g - (d+r:ℕ) ≤ labelEntropy D g := by
    apply labelEntropy_lower hd
    intro y _
    have hv := hc.fiber_bound D y
    simp only [image_id] at hv
    calc
      _ ≤ ((differences D).card : ℝ) * 2^d := by
        unfold multiplicity
        exact_mod_cast hv
      _ ≤ 2^r * D.card * (2:ℝ)^d := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by rw [pow_add]; ring
  rw [abs_of_nonneg (sub_nonneg.mpr (labelEntropy_upper hd g))]
  linarith

end EntropySlopes
