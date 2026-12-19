import MovingExceptions.OpenRank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding

/-! The products of arbitrary univariate bases are linearly independent.
A dual functional in one variable extracts one coefficient at a time. -/
namespace MovingExceptions

open Module Submodule

variable {σ : Type*} [Fintype σ] {N : σ → ℕ}

noncomputable def tensorTerm (g : ∀ i, Fin (N i) → ℝ → ℝ)
    (b : ∀ i, Fin (N i)) (x : σ → ℝ) := ∏ i, g i (b i) (x i)

noncomputable def tensorSpace (g : ∀ i, Fin (N i) → ℝ → ℝ) :=
  span ℝ (Set.range (tensorTerm g))

theorem tensor_independent [DecidableEq σ] (g : ∀ i, Fin (N i) → ℝ → ℝ)
    (hi : ∀ i, LinearIndependent ℝ (g i)) : LinearIndependent ℝ (tensorTerm g) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc b
  let u (s : Finset σ) (d : ∀ i, Fin (N i)) (x : σ → ℝ) (j : σ) :=
    if j ∈ s then (if b j = d j then (1:ℝ) else 0) else g j (d j) (x j)
  have h (s : Finset σ) (x : σ → ℝ) :
      (∑ d, c d * ∏ j, u s d x j) = 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      simpa [Finset.sum_apply,tensorTerm,u] using congrFun hc x
    | @insert i s hsi ih =>
      obtain ⟨l,hl⟩ := coordinates_of_independent _ (hi i)
      let a (d : ∀ i, Fin (N i)) := c d * ∏ j ∈ Finset.univ.erase i, u s d x j
      have he : ∑ d, a d • g i (d i) = 0 := by
        funext t
        rw [Finset.sum_apply,Pi.zero_apply,← ih (Function.update x i t)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        have hh : ∏ j ∈ Finset.univ.erase i, u s d (Function.update x i t) j =
            ∏ j ∈ Finset.univ.erase i, u s d x j :=
          Finset.prod_congr rfl fun j hj => by
            simp only [u,Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hh,← mul_assoc]
        simp [a,u,hsi]
      have he' := congrFun (congrArg l he) (b i)
      rw [map_zero,Pi.zero_apply,map_sum,Finset.sum_apply] at he'
      apply Eq.trans _ he'
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      have hh : ∏ j ∈ Finset.univ.erase i, u (insert i s) d x j =
          ∏ j ∈ Finset.univ.erase i, u s d x j :=
        Finset.prod_congr rfl fun j hj => by simp [u,(Finset.mem_erase.mp hj).1]
      rw [hh,← mul_assoc,map_smul,hl]
      change a d * u (insert i s) d x i = _
      simp [u,Pi.single_apply]
  have he := h Finset.univ 0
  rw [Finset.sum_eq_single b] at he
  · simpa [u] using he
  · intro d _ hd
    have hne : ∃ i, b i ≠ d i := by
      by_contra! h
      exact hd (funext h).symm
    obtain ⟨i,hi⟩ := hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [u,hi]),mul_zero]
  · simp

theorem tensor_dimension [DecidableEq σ] (g : ∀ i, Fin (N i) → ℝ → ℝ)
    (hi : ∀ i, LinearIndependent ℝ (g i)) :
    finrank ℝ (tensorSpace g) = ∏ i, N i := by
  have h : Fintype.card (∀ i, Fin (N i)) = finrank ℝ (tensorSpace g) :=
    linearIndependent_iff_card_eq_finrank_span.mp (tensor_independent g hi)
  rw [← h,Fintype.card_pi]
  simp

end MovingExceptions
