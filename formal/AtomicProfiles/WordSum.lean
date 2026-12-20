import AtomicProfiles.WordPoint

/-! For uniformly chosen words, each digit has mean k/n. Sum the
one-step carry identity to obtain the exact mean of the real point. -/

noncomputable section
namespace AtomicProfiles
open Finset

variable {b n k : ℕ}

lemma rotate_words (n k : ℕ) :
    ((range n).powersetCard k).image (rotate n) = (range n).powersetCard k := by
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    exact rotate_word hs
  · rw [card_image_of_injective _ (rotate_injective n)]

lemma sum_wordNumber (hb : 2 ≤ b) (hn : 0 < n) (hk : 0 < k) :
    (∑ s ∈ (range n).powersetCard k, wordNumber b n s) =
      ((n.choose k:ℝ)*k) / ((b-1:ℝ)*n) := by
  let u := (range n).powersetCard k
  have he : b * (∑ s ∈ u, wordNumber b n s) =
      (∑ s ∈ u, wordNumber b n s) + ∑ s ∈ u, (carry n s:ℝ) := by
    rw [mul_sum]
    calc
      _ = ∑ s ∈ u, (wordNumber b n (rotate n s) + (carry n s:ℝ)) := by
        exact sum_congr rfl (fun s hs => wordNumber_shift hb hn (mem_powersetCard.mp hs).1)
      _ = _ := by
        rw [sum_add_distrib,
          ← sum_image (f := wordNumber b n) (rotate_injective n).injOn, rotate_words]
  have hc : (n:ℝ) * (∑ s ∈ u, (carry n s:ℝ)) = (n.choose k:ℝ) * k := by
    exact_mod_cast count_carries hn hk
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  rw [eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hb'.ne') (by positivity))]
  change (∑ s ∈ u, wordNumber b n s) * _ = _
  linear_combination (n:ℝ) * he + hc

end AtomicProfiles
