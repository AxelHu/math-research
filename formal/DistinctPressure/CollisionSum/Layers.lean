import DistinctPressure.CollisionSum.Row

/-! Only strict refinements can incur a charge. Summing by the increase in
the number of occupied cells avoids a lower bound on the smallest atom and
an a priori bound on the total number of scales. -/

noncomputable section
namespace DistinctPressure.CollisionSum

open Finset Real
open scoped Classical

variable {X V : Type*} [Fintype X]

/-- Number of labels attained by the source support. -/
def occupied (v : X → V) : ℕ := (univ.image v).card

lemma occupied_le (v : X → V) : occupied v ≤ Fintype.card X := by
  unfold occupied
  exact card_image_le.trans_eq card_univ

lemma occupied_pos [Nonempty X] (v : X → V) : 0 < occupied v := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact card_pos.mpr ⟨v x, mem_image_of_mem v (mem_univ x)⟩

/-- Equal counts under a refinement imply equality of the two partitions. -/
lemma occupied_step {c v : X → V} {parent : V → V} (he : ∀ x, c x = parent (v x)) :
    occupied c ≤ occupied v ∧
      (occupied c = occupied v → ∀ x y, c y = c x → v y = v x) := by
  have hc : univ.image c = (univ.image v).image parent := by
    rw [image_image, show c = parent ∘ v from funext he]
  unfold occupied
  rw [hc]
  refine ⟨card_image_le, ?_⟩
  intro h x y hy
  rw [he y, he x] at hy
  exact card_image_iff.mp h (mem_image_of_mem v (mem_univ y))
    (mem_image_of_mem v (mem_univ x)) hy

/-- Increase in the number of occupied labels pays for at most one copy
of the additive error whenever the entropy increases. -/
lemma refinement_charge (p : X → ℝ) {c v : X → V} {parent : V → V}
    (he : ∀ x, c x = parent (v x))
    {r δ : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ δ) (h : conditional p c v ≤ r + δ) :
    entropy p v - entropy p c ≤ r + ((occupied v : ℝ) - occupied c) * δ := by
  have href : ∀ x y, v y = v x → c y = c x := by
    intro x y hy
    rw [he x, he y, hy]
  rw [conditional_of_refinement p c v href] at h
  obtain ⟨hmono, heq⟩ := occupied_step he
  rcases hmono.eq_or_lt with ht | ht
  · rw [ht, sub_self, zero_mul, add_zero]
    rw [entropy_same (v := v) (w := c) p (fun x y => ⟨href x y, heq ht x y⟩), sub_self]
    exact hr
  have hstep : (occupied c : ℝ) + 1 ≤ occupied v := by exact_mod_cast ht
  exact h.trans (add_le_add le_rfl (le_mul_of_one_le_left hd (by linarith only [hstep])))

/-- The total error depends on the source support, not on the number of levels. -/
theorem sum_refinements [Nonempty X] (p : X → ℝ) (v : ℕ → X → V)
    (parent : ℕ → V → V) (he : ∀ j x, v j x = parent j (v (j+1) x))
    (r : ℕ → ℝ) {δ : ℝ} (hd : 0 ≤ δ) (n : ℕ)
    (hr : ∀ j < n, 0 ≤ r j)
    (step : ∀ j < n, conditional p (v j) (v (j+1)) ≤ r j + δ) :
    entropy p (v n) - entropy p (v 0) ≤
      ∑ j ∈ range n, r j + ((Fintype.card X : ℝ) - 1) * δ := by
  have hs :
      ∑ j ∈ range n, (entropy p (v (j+1)) - entropy p (v j)) ≤
      ∑ j ∈ range n, (r j + ((occupied (v (j+1)) : ℝ) - occupied (v j)) * δ) :=
    sum_le_sum fun j hj =>
      refinement_charge p (he j) (hr j (mem_range.mp hj)) hd (step j (mem_range.mp hj))
  rw [sum_range_sub (fun j => entropy p (v j)), sum_add_distrib, ← sum_mul,
    sum_range_sub (fun j => (occupied (v j) : ℝ))] at hs
  have hmax : (occupied (v n) : ℝ) ≤ Fintype.card X := by exact_mod_cast occupied_le (v n)
  have hmin : (1 : ℝ) ≤ occupied (v 0) := by exact_mod_cast occupied_pos (v 0)
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub hmax hmin) hd))

variable [Fintype V] [Nonempty V]

def penalty (V : Type*) [Fintype V] (a : ℝ) : ℝ :=
  log (1 + ((Fintype.card V : ℝ) - 1) * a) / log 2

lemma penalty_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ penalty V a := by
  have hs : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  exact div_nonneg (log_nonneg (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs) ha)))
    (log_nonneg (by norm_num))

/-- There are no hypotheses relating reports or row lengths on different levels.
A new public random variable and a new report alphabet are allowed each time. -/
theorem cumulative_entropy [Nonempty X] {p : X → ℝ}
    (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (v : ℕ → X → V) (parent : ℕ → V → V)
    (he : ∀ j x, v j x = parent j (v (j+1) x))
    (n : ℕ) (k : ℕ → ℕ) (hk : ∀ j < n, 0 < k j)
    {G Z : ℕ → Type*} [∀ j, Fintype (G j)]
    (q : ∀ j, G j → ℝ) (hq : ∀ j < n, ∀ g, 0 ≤ q j g)
    (hq1 : ∀ j < n, ∑ g, q j g = 1)
    (z : ∀ j, G j → Row X (k j) → Z j)
    {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ j < n, ∀ x y, (∀ i, v j (y i) = v j (x i)) →
      collision (q j) (z j) x y ≤
        a ^ hamming (fun i => v (j+1) (x i)) (fun i => v (j+1) (y i))) :
    entropy p (v n) - entropy p (v 0) ≤
      (∑ j ∈ range n, reported (wordLaw p (k j)) (q j)
        (fun r i => v j (r i)) (z j) / (k j : ℝ)) +
      ((Fintype.card X : ℝ) - 1) * penalty V a := by
  let R := fun j => reported (wordLaw p (k j)) (q j) (fun r i => v j (r i)) (z j)
  have hn (j : ℕ) (hj : j < n) : 0 ≤ R j :=
    reported_nonneg (wordLaw_pos hp (k j)) (hq j hj) _ _
  refine sum_refinements p v parent he (fun j => R j / (k j : ℝ))
    (penalty_nonneg ha) n (fun j hj => div_nonneg (hn j hj) (Nat.cast_nonneg _)) ?_
  intro j hj
  have hs := row_entropy hp hp1 (hq j hj) (hq1 j hj)
    (v j) (v (j+1)) (z j) ha (hc j hj)
  have hk' : (0 : ℝ) < k j := by exact_mod_cast hk j hj
  apply (mul_le_mul_iff_right₀ hk').mp
  rw [mul_add, mul_div_cancel₀ _ hk'.ne']
  exact hs

end DistinctPressure.CollisionSum
