import EntropyIncrements.ZeroEntropy
import EntropyIncrements.ExactPower

/-!
# Constant coordinates and blocks of full entropy

The only use of superadditivity in the characterization is for
two disjoint sets. The converse follows by cancelling a fixed
translate in every fibre.
-/

noncomputable section
open Finset Real

namespace EntropyIncrements.Gauss

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
variable {G : Type*} [AddCommGroup G]
variable {w : ∀ i, Ω i → ℝ} (X : ∀ i, Ω i → G)

/-- The law on all configurations is used even when the sum is over
one coordinate. This definition unfolds to the formula for the
countable product theorem. -/
def subsetEntropy (w : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → G) (s : Finset I) :=
  countableEntropy (weight w) (fun a => ∑ i ∈ s, X i (a i))

/-- Every omitted coordinate has a single signal value. -/
def containsRandom (X : ∀ i, Ω i → G) (s : Finset I) : Prop :=
  ∀ i, i ∉ s → ∀ a b, X i a = X i b

variable (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
variable (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))

omit [DecidableEq I] in
include hw hs in
theorem subset_nonneg (s : Finset I) : 0 ≤ subsetEntropy w X s :=
  countable_nonneg (weight_pos hw) (weight_hasSum hw hs) _

include hw hs he in
theorem singleton_zero (i : I) :
    subsetEntropy w X {i} = 0 ↔ ∀ a b, X i a = X i b := by
  unfold subsetEntropy
  rw [countable_zero_iff (weight_pos hw) (weight_hasSum hw hs) (weight_entropy_summable hw hs he)]
  simp only [sum_singleton]
  constructor
  · intro h a b
    have hn : Nonempty (∀ i, Ω i) := by
      by_contra! hempty
      have hz := (weight_hasSum hw hs).tsum_eq
      simp at hz
    obtain ⟨u⟩ := hn
    simpa only [Function.update_self] using
      h (Function.update u i a) (Function.update u i b)
  exact fun h _ _ => h _ _

theorem full_of_contains (w : ∀ i, Ω i → ℝ) (s : Finset I)
    (hc : containsRandom X s) : subsetEntropy w X s = subsetEntropy w X univ := by
  apply countable_fibres
  intro a b
  have he' : (∑ i ∈ univ \ s, X i (a i)) = ∑ i ∈ univ \ s, X i (b i) :=
    sum_congr rfl fun i hi => hc i (mem_sdiff.mp hi).2 _ _
  rw [← sum_sdiff (subset_univ s) (f := fun i => X i (a i)),
    ← sum_sdiff (subset_univ s) (f := fun i => X i (b i)),he',add_right_inj]

include hw hs he in
theorem full_iff_contains (s : Finset I)
    (hd : ∀ i, i ∉ s → shifted (subsetEntropy w X s) + shifted (subsetEntropy w X {i}) ≤
      shifted (subsetEntropy w X univ)) :
    subsetEntropy w X s = subsetEntropy w X univ ↔ containsRandom X s := by
  refine ⟨?_,full_of_contains X w s⟩
  intro h i hi
  apply (singleton_zero X hw hs he i).mp
  apply le_antisymm _ (subset_nonneg X hw hs _)
  by_contra! hpos
  have ht := hd i hi
  rw [h] at ht
  exact (lt_add_of_pos_right _ (RealData.shifted_pos hpos)).not_ge ht

end EntropyIncrements.Gauss
