import QuarterGap.Bucket

/-! Bound the weight of a shell by counting only its occupied high cells. -/

noncomputable section

namespace QuarterGap.Law

open Real Finset

variable {A I : Type*} [Fintype A] [DecidableEq I]

def weight (P : Law A) (s : Finset A) : ℝ := ∑ a ∈ s, P.p a

theorem weight_nonneg (P : Law A) (s : Finset A) : 0 ≤ P.weight s :=
  sum_nonneg fun a _ => (P.pos a).le

theorem weight_mono (P : Law A) {s t : Finset A} (h : s ⊆ t) :
    P.weight s ≤ P.weight t :=
  sum_le_sum_of_subset_of_nonneg h (fun a _ _ => (P.pos a).le)

theorem weight_card (P : Law A) (X : A → I) (k t : ℕ) (s : Finset A)
    (hb : ∀ a ∈ s, P.bucket X k a = t) :
    ∑ i ∈ s.image X, P.mass X i ≤ (s.image X).card * exp (bits t + log 2 - bits k) := by
  calc
    _ ≤ ∑ _i ∈ s.image X, exp (bits t + log 2 - bits k) := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      rw [← hb a ha]
      exact P.cell_bound X k a
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- A conditional shell bound in each high cell can be summed over
the candidate set. Its high-cell weight is at most one and also
at most its cardinality times the largest cell probability. -/
theorem shell_cells (P : Law A) (X : A → I) (k t : ℕ) (s : Finset A)
    (hb : ∀ a ∈ s, P.bucket X k a = t) {b : ℝ} (hb0 : 0 ≤ b)
    (h : ∀ a ∈ s, P.weight (s.filter fun x => X x = X a) ≤ b * P.mass X (X a)) :
    P.weight s ≤ b ∧
    P.weight s ≤ b * ((s.image X).card * exp (bits t + log 2 - bits k)) := by
  have hu : P.weight s ≤ b * ∑ i ∈ s.image X, P.mass X i := by
    rw [weight,← sum_fiberwise_of_maps_to
      (t := s.image X) (fun a ha => mem_image_of_mem X ha),mul_sum]
    refine sum_le_sum ?_
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact h a ha
  have hm : ∑ i ∈ s.image X, P.mass X i ≤ 1 := by
    rw [← P.sum_mass X]
    exact sum_le_sum_of_subset_of_nonneg (image_mono X (subset_univ s))
      (fun _ _ _ => P.mass_nonneg _ _)
  exact ⟨hu.trans (mul_le_of_le_one_right hb0 hm),
    hu.trans (mul_le_mul_of_nonneg_left (P.weight_card X k t s hb) hb0)⟩

end QuarterGap.Law
