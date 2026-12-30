module
public import RankTransport.Cube

/-!
# Recovering every pair from the open triangular rank function
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

lemma step_below (S : Finset ℝ) (p : ℝ) :
    ∃ q, q < p ∧ ∀ z ∈ S, z < p ↔ z ≤ q := by
  let T := insert (p - 1) (S.filter fun z => z < p)
  let h : T.Nonempty := ⟨p-1,mem_insert_self _ _⟩
  have hq : T.max' h < p := by
    rcases mem_insert.mp (max'_mem T h) with he|he
    · linarith
    exact (mem_filter.mp he).2
  refine ⟨T.max' h,hq,fun z hz => ⟨fun hp => ?_, fun hu => hu.trans_lt hq⟩⟩
  exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hz,hp⟩))

lemma step_above (S : Finset ℝ) (p : ℝ) :
    ∃ q, p < q ∧ ∀ z ∈ S, p < z ↔ q ≤ z := by
  let T := insert (p + 1) (S.filter fun z => p < z)
  let h : T.Nonempty := ⟨p+1,mem_insert_self _ _⟩
  have hq : p < T.min' h := by
    rcases mem_insert.mp (min'_mem T h) with he|he
    · linarith
    exact (mem_filter.mp he).2
  refine ⟨T.min' h,hq,fun z hz => ⟨fun hp => ?_, fun hu => hq.trans_le hu⟩⟩
  exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hz,hp⟩))

def countSlice (b s : I → ℝ) (p t : ℝ) := #{i | b i = p ∧ t ≤ s i}

lemma slice_difference (b s : I → ℝ) (u p t : ℝ)
    (hu : u < p) (h : ∀ i, b i < p ↔ b i ≤ u) :
    countSlice b s p t + profileCount b s u t = profileCount b s p t := by
  unfold countSlice profileCount
  rw [card_filter,card_filter,card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (b i) p with he|he|he
  · simp [he.ne,he.le,(h i).mp he]
  · simp [he,not_le.mpr hu]
  simp [he.ne',not_le.mpr he,not_le.mpr (hu.trans he)]

lemma slices_eq (b s : I → ℝ) (b' s' : J → ℝ)
    (h : ∀ p t, p < t → profileCount b s p t = profileCount b' s' p t)
    (p t : ℝ) (hpt : p < t) : countSlice b s p t = countSlice b' s' p t := by
  obtain ⟨u,hu,he⟩ := step_below (univ.image b ∪ univ.image b') p
  have h₁ := slice_difference b s u p t hu
    (fun i => he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
  have h₂ := slice_difference b' s' u p t hu
    (fun i => he _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
  rw [h _ _ (hu.trans hpt),h _ _ hpt] at h₁
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

def mark (b s : I → ℝ) (i : I) := (b i,s i)

lemma fiber_difference (b s : I → ℝ) (p t v : ℝ)
    (hv : t < v) (h : ∀ i, t < s i ↔ v ≤ s i) :
    Fintype.card {i // mark b s i = (p,t)} + countSlice b s p v = countSlice b s p t := by
  unfold countSlice
  rw [Fintype.card_subtype,card_filter,card_filter,card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy t (s i) with he|he|he
  · simp [mark,he.ne',he.le,(h i).mp he]
  · simp [mark,← he,not_le.mpr hv]
  simp [mark,he.ne,not_le.mpr he,not_le.mpr (he.trans hv)]

lemma fiber_card_eq (b s : I → ℝ) (b' s' : J → ℝ)
    (h₁ : ∀ i, b i < s i) (h₂ : ∀ i, b' i < s' i)
    (h : ∀ p t, p < t → profileCount b s p t = profileCount b' s' p t)
    (a : ℝ × ℝ) :
    Fintype.card {i // mark b s i = a} = Fintype.card {j // mark b' s' j = a} := by
  obtain ⟨p,t⟩ := a
  by_cases hpt : p < t
  · obtain ⟨v,hv,he⟩ := step_above (univ.image s ∪ univ.image s') t
    have e₁ := fiber_difference b s p t v hv
      (fun i => he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
    have e₂ := fiber_difference b' s' p t v hv
      (fun i => he _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    rw [slices_eq _ _ _ _ h _ _ (hpt.trans hv),slices_eq _ _ _ _ h _ _ hpt] at e₁
    exact Nat.add_right_cancel (e₁.trans e₂.symm)
  have hi (i : I) : mark b s i ≠ (p,t) := by
    simp only [mark]
    rintro ⟨rfl,rfl⟩
    exact hpt (h₁ i)
  have hj (i : J) : mark b' s' i ≠ (p,t) := by
    simp only [mark]
    rintro ⟨rfl,rfl⟩
    exact hpt (h₂ i)
  simp [hi,hj]

/-- The multiset of effective pairs is independent of how ties in the
greedy elimination were broken, including at zero error. -/
theorem matching_profiles (b s : I → ℝ) (b' s' : J → ℝ)
    (h₁ : ∀ i, b i < s i) (h₂ : ∀ i, b' i < s' i)
    (h : ∀ p t, p < t → profileCount b s p t = profileCount b' s' p t) :
    ∃ e : I ≃ J, (∀ i, b' (e i) = b i) ∧ ∀ i, s' (e i) = s i := by
  let F (a : ℝ × ℝ) := Fintype.equivOfCardEq (fiber_card_eq b s b' s' h₁ h₂ h a)
  let e := (Equiv.sigmaFiberEquiv (mark b s)).symm.trans
    ((Equiv.sigmaCongrRight F).trans (Equiv.sigmaFiberEquiv (mark b' s')))
  have he (i : I) : mark b' s' (e i) = mark b s i :=
    (F (mark b s i) ⟨i,rfl⟩).property
  exact ⟨e,fun i => congrArg Prod.fst (he i),fun i => congrArg Prod.snd (he i)⟩

end
end PhasePrices.RankTransport
