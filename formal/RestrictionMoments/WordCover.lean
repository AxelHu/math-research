import FourierEnvelopes.Costs
import RestrictionMoments.Perfect

/-!
# Covering all zero words by small families of minimal equations

For each position we choose one minimal equation containing it.
Overlaps are allowed. There are at most `2^(m*m)` records on `m`
positions before the ratio information is added.
-/

namespace RestrictionMoments

noncomputable section
open Finset SemigroupLimits FourierEnvelopes
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
    {S : Set ℤ} {R : Finset ℚ} {n : ℕ} {k : A → ℤ} {w : A → ℂ} {δ : ℝ}

def otherFamilies (J : Type*) [Fintype J] [DecidableEq J] :=
  (univ.image (fun p : J → Finset J => univ.image p)).filter
    (fun E => ¬ Pairing E ∧ touched E = univ)

def familyMass (k : A → ℤ) (w : A → ℂ) (E : Finset (Finset J)) :=
  ∑ x : J → A with Satisfies k E x, ∏ i, ‖w (x i)‖

def wordMass (J : Type*) [Fintype J] [DecidableEq J] (k : A → ℤ) (w : A → ℂ) :=
  ∑ x : J → A with ∑ i, k (x i) = 0, ∏ i, ‖w (x i)‖

omit [Fintype A] in
theorem covers_words (x : J → A) (h : ∑ i, k (x i) = 0) :
    ∃ E ∈ perfect (univ : Finset J) ∪ otherFamilies J, Satisfies k E x := by
  choose p hp hq using (minimal_through (k ∘ x) h)
  let E := univ.image p
  have ht : touched E = univ := eq_univ_of_forall fun i =>
    mem_touched.mpr ⟨p i, mem_image_of_mem p (mem_univ i), hp i⟩
  refine ⟨E, ?_, ?_⟩
  · by_cases he : Pairing E
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he, ht⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_image.mpr ⟨p, mem_univ _, rfl⟩, he, ht⟩)
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hq i

theorem cover_mass (J : Type*) [Fintype J] [DecidableEq J] (k : A → ℤ) (w : A → ℂ) :
    wordMass J k w ≤
      (∑ E ∈ perfect (univ : Finset J), familyMass k w E) +
        ∑ E ∈ otherFamilies J, familyMass k w E := by
  have hd : Disjoint (perfect (univ : Finset J)) (otherFamilies J) := by
    refine disjoint_left.mpr fun _ he hf => ?_
    exact (mem_filter.mp hf).2.1 (mem_filter.mp he).2.1
  rw [← sum_union hd]
  simp only [wordMass, familyMass, sum_filter]
  rw [sum_comm (s := perfect (univ : Finset J) ∪ otherFamilies J)]
  refine sum_le_sum (s := (univ : Finset (J → A)))
    (f := fun x => if ∑ i, k (x i) = 0 then ∏ i, ‖w (x i)‖ else 0) ?_
  intro x _
  have hp : 0 ≤ ∏ i, ‖w (x i)‖ := prod_nonneg fun _ _ => norm_nonneg _
  have hnn (E : Finset (Finset J)) :
      0 ≤ if Satisfies k E x then ∏ i, ‖w (x i)‖ else 0 := by
    split <;> first | exact hp | exact le_rfl
  dsimp only
  split
  · rename_i h
    obtain ⟨E, hE, he⟩ := covers_words x h
    have hh := single_le_sum
      (f := fun F => if Satisfies k F x then ∏ i, ‖w (x i)‖ else 0)
      (fun F _ => hnn F) hE
    simpa only [if_pos he] using hh
  · exact sum_nonneg fun E _ => hnn E

theorem other_mass (d : A) (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hsize : Fintype.card J ≤ n) (hk : ∀ a, k a ∈ S) (hn : ∀ a, k a ≠ 0)
    (hi : Function.Injective k) (hw : ∑ a, ‖w a‖^2 ≤ 1)
    (hδ : 0 ≤ δ) (hm : ∀ a, ‖w a‖ ≤ δ) :
    (∑ E ∈ otherFamilies J, familyMass k w E) ≤
      ((Fintype.card (J → Finset J) : ℝ) * Fintype.card (FourierEnvelopes.Table J R)) * δ := by
  have hc : (otherFamilies J).card ≤ Fintype.card (J → Finset J) :=
    (card_filter_le _ _).trans (card_image_le.trans (card_le_univ _))
  apply (sum_le_sum (g := fun _ => (Fintype.card (FourierEnvelopes.Table J R) : ℝ) * δ) ?_).trans
  · rw [sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
  · intro E he
    obtain ⟨_,hb,ht⟩ := mem_filter.mp he
    have hu := total_cost (v := fun _ : J => w) d hR h₀ hsize hk hn hi
      (fun _ => hw) hδ (fun _ => hm) hb
    simpa only [ht, pinned_univ] using hu

end
end RestrictionMoments
