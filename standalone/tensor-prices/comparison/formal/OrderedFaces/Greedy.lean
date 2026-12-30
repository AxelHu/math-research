module

public import OrderedFaces.Pivot

@[expose] public section

/-!
# Correcting phases in decreasing order of mass

All constants are chosen before the weights. At the lightest
point of a set, one pivot controls the new correction. Corrections
already made on the heavier points cost no more at the new scale.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

variable {X : Type} [Fintype X]

def Tests (M : Submodule ℤ (X → ℤ)) (K : (X → ℤ) → ℝ) (A : Finset X)
    (w : X → ℝ) (t : X → UnitAddCircle) (D : ℝ) : Prop :=
  ∀ B ⊆ A, B.Nonempty → ∀ z ∈ onSet M B, ∀ b : ℝ, 0 ≤ b →
    (∀ x ∈ B, b ≤ w x) → b * delta (eval t z) ≤ K z * D

def Corrects (M : Submodule ℤ (X → ℤ)) (K : (X → ℤ) → ℝ) (A : Finset X)
    (C : ℝ) : Prop :=
  ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → ∀ t D, 0 ≤ D → Tests M K A w t D →
    ∃ u, Matches M A t u ∧ ∀ y, w y * delta (u y) ≤ C * D

theorem greedy (M : Submodule ℤ (X → ℤ)) (K : (X → ℤ) → ℝ)
    (hK : ∀ z, 0 ≤ K z) (A : Finset X) :
    ∃ C, 0 ≤ C ∧ Corrects M K A C := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · have prior (x : A) := ih (A.erase x.val) (Finset.erase_ssubset x.property)
      choose C hC hc using prior
      choose g hg using fun x : A => pivot (onSet M A) x.val
      let F (x : A) := C x + (K (g x) + weight (g x) * C x)
      have hf (x : A) : 0 ≤ F x := add_nonneg (hC x)
        (add_nonneg (hK _) (mul_nonneg (weight_nonneg _) (hC x)))
      refine ⟨∑ x, F x, Finset.sum_nonneg (fun x _ => hf x), ?_⟩
      intro w hw t D hD h
      obtain ⟨a, ha, hm⟩ := Finset.exists_min_image A w hA
      let x : A := ⟨a, ha⟩
      obtain ⟨u, hu, hd⟩ := hc x w hw t D hD (fun B hB =>
        h B (Finset.Subset.trans hB (Finset.erase_subset _ _)))
      obtain ⟨e, he, he'⟩ := extend_one ha (hg x) hu
      refine ⟨_, he, fun y => ?_⟩
      have low := Finset.single_le_sum (s := Finset.univ) (f := F)
        (fun z _ => hf z) (Finset.mem_univ x)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right low hD)
      unfold F
      rw [add_mul]
      by_cases hy : y = a
      · rw [hy, Function.update_self]
        have hu' : w a * delta (eval u (g x)) ≤ weight (g x) * (C x * D) := by
          apply delta_eval _ _ (hw a)
          intro z hz
          exact (mul_le_mul_of_nonneg_right (hm z (inside (hg x).1 hz))
            (delta_nonneg _)).trans (hd z)
        have ht := h A (by rfl) hA _ (hg x).1 _ (hw a) hm
        refine le_trans (mul_le_mul_of_nonneg_left he' (hw a)) ?_
        rw [mul_add, add_mul, mul_assoc (weight _)]
        exact (add_le_add ht hu').trans (le_add_of_nonneg_left (mul_nonneg (hC x) hD))
      rw [Function.update_of_ne hy]
      exact (hd y).trans (le_add_of_nonneg_right (mul_nonneg
        (add_nonneg (hK _) (mul_nonneg (weight_nonneg _) (hC x))) hD))
    rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    refine ⟨0, le_rfl, ?_⟩
    intro w _ t D _ _
    refine ⟨0, ⟨fun z hz => ?_, fun _ _ => rfl⟩, by simp⟩
    have : z = 0 := funext fun y => hz.2 y (Finset.notMem_empty y)
    rw [this, map_zero, map_zero]

end OrderedPhases.Power.Faces
