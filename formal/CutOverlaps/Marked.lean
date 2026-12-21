import CutOverlaps.Rows

/-!
# Tests confined to marked indices

Unmarked coordinates can be fixed arbitrarily. A comparison row is only
required when the index is both marked and good.
-/

noncomputable section
namespace CutOverlaps
open Finset DependentOverlaps.Reveal

variable {ι α : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    {E : Finset (ι → α)} {q : α → ℝ} {p : ι → α → ℝ}
    {marked : Finset ι} {r : ℝ}

def Tested (E : Finset (ι → α)) (marked : Finset ι) (q : α → ℝ) (r : ℝ) : Prop :=
  ∀ t ⊆ marked, ∀ x, (∑ y ∈ fiber E t x, ∏ i ∈ t, q (y i)) ≤ r ^ t.card

lemma Tested.sections (h : Tested E marked q r) (hq : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) :
    Sections E (fun _ => q) (fun i => if i ∈ marked then r else 1) := by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro x
    by_cases hs : s ⊆ marked
    · refine (h s hs x).trans_eq ?_
      rw [← prod_const]
      exact prod_congr rfl fun i hi => (if_pos (hs hi)).symm
    obtain ⟨i,hi,hm⟩ := not_subset.mp hs
    have hsub := erase_ssubset hi
    rw [← sum_fiberwise (fiber E s x) (fun y => y i)]
    calc
      _ ≤ ∑ a, q a * ∏ j ∈ s.erase i, (if j ∈ marked then r else 1) := by
        refine sum_le_sum fun a _ => ?_
        calc
          _ = q a * ∑ y ∈ fiber E (s.erase i) (Function.update x i a),
                ∏ j ∈ s.erase i, q (y j) := by
            rw [← fiber_update E x hi, mul_sum]
            refine sum_congr rfl fun y hy => ?_
            rw [← mul_prod_erase _ _ hi, (mem_filter.mp hy).2]
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih _ hsub _) (hq a)
      _ = _ := by
        rw [← sum_mul, h1, one_mul, ← mul_prod_erase s (fun j =>
          if j ∈ marked then r else 1) hi, if_neg hm, one_mul]

variable [Fintype ι]

theorem Tested.resample (h : Tested E marked q r) (hq : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) (hp : ∀ i x, 0 ≤ p i x) (hrow : ∀ i, ∑ a, p i a = 1)
    {δ : ℝ} (hd : 0 ≤ δ) (good : Finset ι)
    (hgood : ∀ i ∈ good, ∀ a, δ * q a ≤ p i a) :
    (∑ y ∈ E, ∏ i, p i (y i)) ≤ (1-δ+δ*r) ^ (good ∩ marked).card := by
  let d (i : ι) := if i ∈ good then δ else 0
  have dd (i : ι) : 0 ≤ d i := by unfold d; split <;> first | exact hd | exact le_rfl
  have low (i : ι) (a : α) : d i * q a ≤ p i a := by
    by_cases hi : i ∈ good
    · simpa [d,hi] using hgood i hi a
    · simpa [d,hi] using hp i a
  refine ((h.sections hq h1).product d dd (fun _ => h1) hrow low).trans_eq ?_
  have same (i : ι) :
      1-d i+d i*(if i ∈ marked then r else 1) =
        if i ∈ good ∩ marked then 1-δ+δ*r else 1 := by
    by_cases hg : i ∈ good <;> by_cases hm : i ∈ marked <;> simp [d,hg,hm]
  simp_rw [same]
  have vf : (univ.filter fun i => i ∈ good ∩ marked) = good ∩ marked := by
    ext
    simp
  rw [← prod_filter, vf, prod_const]

lemma many_retained (good marked : Finset ι)
    (hg : 3 * Fintype.card ι ≤ 4 * good.card)
    (hm : 3 * Fintype.card ι ≤ 4 * marked.card) :
    Fintype.card ι ≤ 2 * (good ∩ marked).card := by
  have u := card_union_add_card_inter good marked
  have a := card_le_univ (good ∪ marked)
  omega

end CutOverlaps
