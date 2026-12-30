module
public import CommutingLifts.ChromaticSliceClique

/-!
# The degree-two truncation in deficit notation, elementary support facts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [LinearOrder V] in
theorem total_zero {a : V → ℕ} (h : ∑ i, a i = 0) : a = 0 := by
  ext i
  have := entry_le_total a i
  exact Nat.eq_zero_of_le_zero (h ▸ this)

theorem peel {a : V → ℕ} {n : ℕ} (h : ∑ i, a i = n+1) :
    ∃ i b, a = b + dot i 1 ∧ ∑ j, b j = n := by
  have hpos : ∃ i, a i ≠ 0 := by
    by_contra! h0
    simp [h0] at h
  obtain ⟨i, hi⟩ := hpos
  let b := Function.update a i (a i - 1)
  have he : a = b + dot i 1 := by
    ext j
    by_cases hj : j = i
    · subst j; simp [b]; omega
    simp [b, hj, dot_ne hj]
  refine ⟨i,b,he,?_⟩
  rw [he] at h
  simpa [sum_add_distrib] using h

theorem total_one {a : V → ℕ} (h : ∑ i, a i = 1) : ∃ i, a = dot i 1 := by
  obtain ⟨i,b,he,hb⟩ := peel (n := 0) h
  exact ⟨i,by rw [he,total_zero hb,zero_add]⟩

theorem total_two {a : V → ℕ} (h : ∑ i, a i = 2) :
    ∃ i j, a = dot i 1 + dot j 1 := by
  obtain ⟨j,b,he,hb⟩ := peel (n := 1) h
  obtain ⟨i,hi⟩ := total_one hb
  exact ⟨i,j,by rw [he,hi]⟩

theorem split_at {a : V → ℕ} {n : ℕ} (i : V) (h : ∑ j, a j = n + a i) :
    ∃ b, b i = 0 ∧ (∑ j, b j) = n ∧ a = b + dot i (a i) := by
  let b := Function.update a i 0
  have he : a = b + dot i (a i) := by
    ext j
    by_cases hj : j = i
    · subst j; simp [b]
    simp [b, hj, dot_ne hj]
  refine ⟨b,by simp [b],?_,he⟩
  have hs := congrArg (fun f : V → ℕ ↦ ∑ j, f j) he
  simp only [Pi.add_apply, sum_add_distrib, dot_total] at hs
  omega

theorem cut_zero_or_dot (a : Source V 2 1) {i j : V} (h : i < j ∧ 2 < a.val i + a.val j) :
    cut i j a.val = 0 ∨ ∃ k, cut i j a.val = dot k 1 := by
  have hw := cut_weight a h
  rcases Nat.eq_zero_or_pos (∑ k, cut i j a.val k) with hx | hx
  · exact Or.inl (total_zero hx)
  exact Or.inr (total_one (by omega))

theorem edgeVector_diag (G : Graph V) (N r : ℕ) (i : V) (a : V → ℕ) :
    edgeVector G N r i i a = 0 := by simp [edgeVector]

theorem cls_diag (G : Graph V) (N r : ℕ) (i : V) (a : V → ℕ) : cls G N r i i a = 0 := by
  simp [cls, edgeVector_diag]

theorem cls_empty (G : Graph V) (N : ℕ) (i j : V) : cls G N 1 i j 0 = 0 := by
  by_cases he : i = j
  · rw [he, cls_diag]
  by_cases hn : 1 ≤ N
  · exact (cls_relations G N 1).dispersed he rfl rfl (by simpa using hn) (fun l ↦ by simp)
  have h0 : N = 0 := by omega
  simp [cls, edgeVector, h0]

end ChromaticSlice

end
end CommutingLifts
