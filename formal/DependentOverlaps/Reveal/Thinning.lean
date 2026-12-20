import DependentOverlaps.Reveal.Cylinders

/-!
A finite expansion of a product of minorized probability laws. The
residual weights are never normalized, so the endpoint δ = 1 is included.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

variable {ι α : Type*} [DecidableEq ι]
variable {s : Finset (ι → α)} {q : α → ℝ} {w : ι → α → ℝ} {r δ : ℝ}

def mixed (w : ι → α → ℝ) (q : α → ℝ) (u t : Finset ι) (y : ι → α) : ℝ :=
  ∏ i ∈ t, if i ∈ u then w i (y i) else q (y i)

private theorem mixed_insert {u t : Finset ι} {i : ι} (hu : i ∉ u) (ht : i ∈ t)
    (y : ι → α) (w : ι → α → ℝ) (q : α → ℝ) (δ : ℝ) :
    mixed w q (insert i u) t y = δ * mixed w q u t y +
      (w i (y i) - δ * q (y i)) * mixed w q u (t.erase i) y := by
  unfold mixed
  rw [← mul_prod_erase _ _ ht, ← mul_prod_erase t (fun j =>
    if j ∈ u then w j (y j) else q (y j)) ht, if_pos (mem_insert_self _ _), if_neg hu]
  have he : (∏ j ∈ t.erase i, if j ∈ insert i u then w j (y j) else q (y j)) =
      ∏ j ∈ t.erase i, if j ∈ u then w j (y j) else q (y j) := by
    refine prod_congr rfl fun j hj => ?_
    simp only [mem_insert, (mem_erase.mp hj).1, false_or]
  rw [he]
  ring

variable [Fintype α] [DecidableEq α]

/-- The product bound holds simultaneously on every section. The rows of
the array may be different, and only those indexed by the section matter. -/
theorem thin_product (hq : ∑ b, q b = 1) (hd : 0 ≤ δ)
    (hs : ∀ t x, (∑ y ∈ fiber s t x, ∏ i ∈ t, q (y i)) ≤ r ^ t.card)
    (t : Finset ι) (x : ι → α)
    (hw : ∀ i ∈ t, ∑ b, w i b = 1)
    (hminor : ∀ i ∈ t, ∀ b, δ * q b ≤ w i b) :
    (∑ y ∈ fiber s t x, ∏ i ∈ t, w i (y i)) ≤ (1-δ+δ*r) ^ t.card := by
  have bound (u : Finset ι) (hut : u ⊆ t) :
      (∑ y ∈ fiber s t x, mixed w q u t y) ≤
        (1-δ+δ*r) ^ u.card * r ^ (t.card - u.card) := by
    induction u using Finset.induction_on generalizing t x with
    | empty => simpa [mixed] using hs t x
    | @insert i u hu ih =>
      obtain ⟨hi,hut'⟩ := insert_subset_iff.mp hut
      have hue : u ⊆ t.erase i := by
        intro j hj
        exact mem_erase.mpr ⟨fun he => hu (he ▸ hj), hut' hj⟩
      have he : ∀ j ∈ t.erase i, j ∈ t := fun _ h => mem_of_mem_erase h
      have hc : u.card + 1 ≤ t.card := by
        simpa only [card_insert_of_notMem hu] using card_le_card hut
      have hres :
          (∑ y ∈ fiber s t x, (w i (y i) - δ * q (y i)) * mixed w q u (t.erase i) y) ≤
            (1-δ) * ((1-δ+δ*r) ^ u.card * r ^ (t.card - (u.card+1))) := by
        rw [← sum_fiberwise (fiber s t x) (fun y => y i)]
        calc
          _ ≤ ∑ b, (w i b - δ * q b) *
              ((1-δ+δ*r) ^ u.card * r ^ (t.card - (u.card+1))) := by
            refine sum_le_sum fun b _ => ?_
            calc
              _ = (w i b - δ * q b) *
                  ∑ y ∈ fiber s (t.erase i) (Function.update x i b),
                    mixed w q u (t.erase i) y := by
                rw [← fiber_update s x hi, mul_sum]
                refine sum_congr rfl fun y hy => ?_
                rw [(mem_filter.mp hy).2]
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hminor i hi b))
                have hb := ih (t.erase i) (Function.update x i b) (fun j hj => hw j (he j hj))
                  (fun j hj => hminor j (he j hj)) hue
                rw [card_erase_of_mem hi, show t.card - 1 - u.card =
                  t.card - (u.card+1) by omega] at hb
                exact hb
          _ = _ := by
            rw [← sum_mul, sum_sub_distrib, ← mul_sum, hq, hw i hi, mul_one]
      simp_rw [mixed_insert hu hi _ w q δ]
      rw [sum_add_distrib, ← mul_sum, card_insert_of_notMem hu, pow_succ]
      have hf := mul_le_mul_of_nonneg_left (ih t x hw hminor hut') hd
      rw [show t.card - u.card = t.card - (u.card+1) + 1 by omega, pow_succ] at hf
      linarith only [hres,hf]
  have h := bound t (Subset.refl _)
  have he (y : ι → α) : mixed w q t t y = ∏ i ∈ t, w i (y i) := by
    exact prod_congr rfl fun i hi => if_pos hi
  simpa only [he, Nat.sub_self, pow_zero, mul_one] using h

end DependentOverlaps.Reveal
