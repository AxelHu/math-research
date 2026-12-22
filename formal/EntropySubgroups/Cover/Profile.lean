import EntropySubgroups.Cover.Blocks

/-!
# Diminishing returns for a fresh copy of the coordinates

The profile at a set `s` is the entropy increase on adding a fresh copy of its
sum to the full signal. The two bounds below use independence in different
ways. Enlarging the set of already added coordinates decreases the next
increment. Starting instead with just the complementary sum increases the
total gain.
-/

open Finset Real EntropyIncrements.Gauss
noncomputable section

namespace EntropySubgroups.Cover

section Law

variable {α β γ G : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [AddCommGroup G] {v : β → ℝ} {u : γ → ℝ} {W : β → G} {U : γ → G}

theorem SameLaw.addLeft (h : SameLaw v u W U) (p : α → ℝ) (X : α → G) :
    SameLaw (joint p v) (joint p u) (plus X W) (plus X U) := by
  intro F
  simp only [Fintype.sum_prod_type, joint, plus, mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, ← mul_sum]
  exact congrArg (p i * ·) (h (fun y => F (X i + y)))

theorem SameLaw.gain_eq (h : SameLaw v u W U) (p : α → ℝ) (X : α → G) :
    gain p v X W = gain p u X U :=
  congrArg₂ (· - ·) (h.addLeft p X).entropy h.entropy

private theorem joint_sum {p : α → ℝ} (hp : ∑ i, p i = 1) (hv : ∑ j, v j = 1) :
    ∑ a, joint p v a = 1 := by
  simp only [Fintype.sum_prod_type, joint, ← mul_sum, hv, mul_one, hp]

private theorem sum_entropy_swap (p : α → ℝ) (q : β → ℝ) (X : α → G) (Z : β → G) :
    discreteEntropy (joint p q) (plus X Z) = discreteEntropy (joint q p) (plus Z X) := by
  simpa only [gain, sub_add_cancel, joint, plus] using gain_swap p q X Z

end Law

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*} [∀ i, Fintype (Ω i)]
  {G : Type*} [AddCommGroup G] {w : ∀ i, Ω i → ℝ}

/-- The first coordinate carries the full sum, the second an independent copy. -/
def augmented (X : ∀ i, Ω i → G) (s : Finset I) := plus (Y X) (Z X s)

def profile (w : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → G) (s : Finset I) : ℝ :=
  discreteEntropy (joint (weight w) (weight w)) (augmented X s) -
    discreteEntropy (weight w) (Y X)

theorem profile_univ (w : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → G) :
    profile w X univ = doubling (weight w) (Y X) := rfl

theorem profile_empty (hsum : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G) :
    profile w X ∅ = 0 := by
  have h : SameLaw (joint (weight w) (weight w)) (weight w) (augmented X ∅) (Y X) := by
    intro F
    rw [Fintype.sum_prod_type]
    simp only [joint, augmented, plus, Z, sum_empty, add_zero]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul, ← mul_sum, weight_sum hsum, mul_one]
  exact sub_eq_zero.mpr h.entropy

/-- Split the second copy into two disjoint blocks, with three independent
samples now supplying the full sum and the two partial sums. -/
theorem augmented_split (hsum : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G)
    {s t : Finset I} (hd : Disjoint s t) :
    SameLaw (joint (weight w) (weight w))
      (joint (joint (weight w) (weight w)) (weight w))
      (augmented X (s ∪ t)) (plus (augmented X s) (Z X t)) := by
  intro F
  refine ((split_law hsum X hd).addLeft (weight w) (Y X) F).trans ?_
  simp only [Fintype.sum_prod_type, augmented, joint, plus, add_assoc, mul_assoc]

theorem profile_increment (hsum : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G)
    {s t : Finset I} (hd : Disjoint s t) :
    profile w X (s ∪ t) - profile w X s =
      gain (weight w) (joint (weight w) (weight w)) (Z X t) (augmented X s) := by
  rw [profile, profile, sub_sub_sub_cancel_right, (augmented_split hsum X hd).entropy,
    sum_entropy_swap]
  rfl

theorem profile_mono (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → G) : Monotone (profile w X) := by
  intro s t hst
  have h := profile_increment hsum X (s := s) (t := t \ s) disjoint_sdiff
  rw [union_sdiff_of_subset hst] at h
  rw [← sub_nonneg, h]
  exact gain_nonneg _ _ _ _ (weight_pos hw) (weight_sum hsum)
    (fun _ => mul_pos (weight_pos hw _) (weight_pos hw _))
    (joint_sum (weight_sum hsum) (weight_sum hsum))

/-- Adding a fresh coordinate to a larger block gives a smaller gain. -/
theorem profile_diminishing (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → G) {s t : Finset I} {i : I} (hst : s ⊆ t) (hi : i ∉ t) :
    profile w X (insert i t) - profile w X t ≤
      profile w X (insert i s) - profile w X s := by
  have his : i ∉ s := fun h => hi (hst h)
  have h := augmented_split hsum X (s := s) (t := t \ s) disjoint_sdiff
  rw [union_sdiff_of_subset hst] at h
  rw [← union_singleton, ← union_singleton,
    profile_increment hsum X (disjoint_singleton_right.mpr hi),
    profile_increment hsum X (disjoint_singleton_right.mpr his),
    h.gain_eq]
  exact gain_add_le _ (joint (weight w) (weight w)) (weight w) _ (augmented X s)
    (Z X (t \ s)) (weight_pos hw) (weight_sum hsum)
    (fun _ => mul_pos (weight_pos hw _) (weight_pos hw _))
    (joint_sum (weight_sum hsum) (weight_sum hsum)) (weight_pos hw) (weight_sum hsum)

/-- The cost of omitting the complement dominates its profile. The extra
noise that separates the two quantities has the complementary law itself. -/
theorem profile_compl_le_D (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → G) (s : Finset I) : profile w X sᶜ ≤ D w X s := by
  rw [D_eq_gain hsum, profile, augmented, sum_entropy_swap]
  change gain (weight w) (weight w) (Z X sᶜ) (Y X) ≤ _
  rw [(full_law hsum X s).gain_eq]
  exact gain_add_le _ (weight w) (weight w) _ (Z X s) (Z X sᶜ)
    (weight_pos hw) (weight_sum hsum) (weight_pos hw) (weight_sum hsum)
    (weight_pos hw) (weight_sum hsum)

end EntropySubgroups.Cover
