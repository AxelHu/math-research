module
public import CommutingLifts.MatroidTestsBag

/-!
# A strict test for spanning sets at q = 2
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Bag

namespace OnPairs

variable {s d : ℕ} (A : OnPairs s d) (m : Bag s)

theorem count_nonneg : 0 ≤ A.count m := by
  unfold count num
  exact sum_nonneg fun _ _ => by split <;> decide

theorem count_pos (h : A.M.closure (used m) = A.M.E) : 0 < A.count m := by
  unfold count num
  refine sum_pos' (fun _ _ => by split <;> decide) ⟨univ, mem_univ _, ?_⟩
  simp [good, used_range, h]

theorem count_zero (h : A.M.closure (used m) ≠ A.M.E) : A.count m = 0 := by
  unfold count num
  refine sum_eq_zero fun U _ => ite_eq_right fun he => h ?_
  refine Set.Subset.antisymm (A.M.closure_subset_ground _) ?_
  rw [← he]
  apply A.M.closure_mono
  rw [← used_range]
  exact Set.image_subset_range _ _

theorem below {H : Set (Edge s)} (hH : A.M.IsFlat H) (hne : H ≠ A.M.E)
    (hu : used m ⊆ H) : A.count m = 0 :=
  A.count_zero m fun he => hne <| Set.Subset.antisymm hH.subset_ground <| calc
    A.M.E = A.M.closure (used m) := he.symm
    _ ⊆ A.M.closure H := A.M.closure_mono hu
    _ = H := hH.closure

theorem count_step (e : Edge s) (h : A.M.closure (insert e (used m)) = A.M.E) :
    A.count m < A.count (one e + m) := by
  let x : Numbered m → Edge s := Sigma.fst
  let y : Option (Numbered m) → Edge s := (Option.elim · e x)
  have hy : hist y = one e + m := by
    rw [hist, Fintype.sum_option]
    exact congrArg (one e + ·) (hist_fst m)
  have hr : Set.range y = insert e (used m) := by
    rw [← used_range]
    ext a
    constructor
    · rintro ⟨_|i,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,rfl⟩
    · rintro (rfl|⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  let b : Numbered m ↪ Option (Numbered m) := Function.Embedding.some
  let f : Finset (Option (Numbered m)) → ℤ := fun J => if A.good y J then 1 else 0
  have hm : A.count m = ∑ J ∈ univ.map (mapEmbedding b).toEmbedding, f J := by
    rw [sum_map]
    unfold count num
    refine sum_congr rfl fun U _ => ?_
    have eq : y '' (U.map b : Set _) = x '' (U : Set _) := by
      rw [coe_map, Set.image_image]
      rfl
    change (if A.good x U then _ else _) = if A.good y (U.map b) then _ else _
    have hb : A.good y (U.map b) ↔ A.good x U := by rw [good, good, eq]
    by_cases hg : A.good x U <;> simp [hb, hg]
  rw [← hy, ← as_hist, hm]
  refine sum_lt_sum_of_subset (subset_univ _) (i := univ) (mem_univ _) ?_ ?_ ?_
  · intro he
    obtain ⟨J, _, hJ⟩ := mem_map.mp he
    have hn : none ∈ J.map b := by rw [show J.map b = univ from hJ]; exact mem_univ _
    simp [b] at hn
  · simp [f, good, hr, h]
  · intro J _ _
    unfold f
    split <;> decide

end OnPairs

end MatroidTests

end
end CommutingLifts
