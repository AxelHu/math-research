import DependentOverlaps.Reveal.Cylinders

/-!
# Resampling a different fraction of each coordinate

A bound on all sections propagates to different single-coordinate laws.
At a site without a useful comparison one can take the retained fraction
to be zero. The residual row is never divided by its mass.
-/

noncomputable section
namespace CutOverlaps
open Finset DependentOverlaps.Reveal

variable {ι α : Type*} {E : Finset (ι → α)}
    {p q : ι → α → ℝ} {r : ι → ℝ}

def Sections (E : Finset (ι → α)) (q : ι → α → ℝ) (r : ι → ℝ) : Prop :=
  ∀ (t : Finset ι) (x : ι → α),
    (∑ y ∈ fiber E t x, ∏ j ∈ t, q j (y j)) ≤ ∏ j ∈ t, r j

variable [Fintype α] [DecidableEq α] [DecidableEq ι]

omit [Fintype α] [DecidableEq α] in
private lemma row_erase {t : Finset ι} {i : ι} (hi : i ∈ t)
    (u : α → ℝ) (p : ι → α → ℝ) (y : ι → α) :
    (∏ j ∈ t, Function.update p i u j (y j)) =
      u (y i) * ∏ j ∈ t.erase i, p j (y j) := by
  rw [← mul_prod_erase _ _ hi, Function.update_self]
  congr 1
  exact prod_congr rfl fun _ hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma Sections.row (h : Sections E q r) (i : ι) (u : α → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hq : ∑ a, q i a = 1) (hu : ∑ a, u a = 1)
    (hc : ∀ a, δ * q i a ≤ u a) :
    Sections E (Function.update q i u) (Function.update r i (1-δ+δ*r i)) := by
  intro t x
  by_cases hi : i ∈ t
  · have hres :
        (∑ y ∈ fiber E t x, (u (y i) - δ*q i (y i)) *
          ∏ j ∈ t.erase i, q j (y j)) ≤ (1-δ) * ∏ j ∈ t.erase i, r j := by
      rw [← sum_fiberwise (fiber E t x) (fun y => y i)]
      calc
        _ ≤ ∑ a, (u a - δ*q i a) * ∏ j ∈ t.erase i, r j := by
          refine sum_le_sum fun a _ => ?_
          calc
            _ = (u a - δ*q i a) *
                ∑ y ∈ fiber E (t.erase i) (Function.update x i a),
                  ∏ j ∈ t.erase i, q j (y j) := by
              rw [← fiber_update E x hi, mul_sum]
              exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
            _ ≤ _ := mul_le_mul_of_nonneg_left (h _ _) (sub_nonneg.mpr (hc a))
        _ = _ := by rw [← sum_mul, sum_sub_distrib, hu, ← mul_sum, hq, mul_one]
    have ho := mul_le_mul_of_nonneg_left (h t x) hδ
    rw [← mul_prod_erase _ r hi] at ho
    have ht (y : ι → α) :
        (∏ j ∈ t, Function.update q i u j (y j)) =
          δ * (∏ j ∈ t, q j (y j)) +
          (u (y i) - δ*q i (y i)) * ∏ j ∈ t.erase i, q j (y j) := by
      rw [row_erase hi, ← mul_prod_erase t (fun j => q j (y j)) hi]
      ring
    have he : (∏ j ∈ t, Function.update r i (1-δ+δ*r i) j) =
        (1-δ+δ*r i) * ∏ j ∈ t.erase i, r j := by
      rw [← mul_prod_erase _ _ hi, Function.update_self]
      congr 1
      exact prod_congr rfl fun _ hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    simp_rw [ht]
    rw [sum_add_distrib, ← mul_sum, he]
    linarith only [hres, ho]
  · have he {j : ι} (hj : j ∈ t) : j ≠ i := ne_of_mem_of_not_mem hj hi
    convert h t x using 1
    · refine sum_congr rfl fun y _ => prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (he hj)]
    · exact prod_congr rfl fun j hj => Function.update_of_ne (he hj) _ _

theorem Sections.replace (h : Sections E q r) (δ : ι → ℝ)
    (hδ : ∀ i, 0 ≤ δ i) (hq : ∀ i, ∑ a, q i a = 1)
    (hp : ∀ i, ∑ a, p i a = 1) (hc : ∀ i a, δ i * q i a ≤ p i a)
    (s : Finset ι) :
    Sections E (fun i => if i ∈ s then p i else q i)
      (fun i => if i ∈ s then 1-δ i+δ i*r i else r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    convert (ih.row i (p i) (δ i) (hδ i) (by simpa [hi] using hq i)
      (hp i) (by simpa [hi] using hc i)) using 1
    all_goals
      funext j
      by_cases hji : j = i
      · subst j
        simp [hi]
      · simp [hji, hi]

variable [Fintype ι]

theorem Sections.product (h : Sections E q r) (δ : ι → ℝ)
    (hδ : ∀ i, 0 ≤ δ i) (hq : ∀ i, ∑ a, q i a = 1)
    (hp : ∀ i, ∑ a, p i a = 1) (hc : ∀ i a, δ i * q i a ≤ p i a) :
    (∑ y ∈ E, ∏ i, p i (y i)) ≤ ∏ i, (1-δ i+δ i*r i) := by
  classical
  have hu : Sections E p (fun i => 1-δ i+δ i*r i) := by
    simpa only [mem_univ, ↓reduceIte] using (h.replace δ hδ hq hp hc univ)
  by_cases he : E.Nonempty
  · obtain ⟨x,_⟩ := he
    have hf : fiber E univ x = E := by
      ext y
      simp [mem_fiber, Agrees]
    simpa only [hf] using hu univ x
  · have hz : E = ∅ := not_nonempty_iff_eq_empty.mp he
    by_cases ha : Nonempty α
    · let x := Classical.choice ha
      simpa [hz,fiber] using hu univ (fun _ => x)
    · haveI : IsEmpty α := not_nonempty_iff.mp ha
      haveI : IsEmpty ι := ⟨fun i => by simpa using hq i⟩
      simp [hz]

end CutOverlaps
