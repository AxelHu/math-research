module
public import CommutingLifts.SelectionWeight

/-!
# Scoring the first and the last new letter
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset
open Fin.Embedding

variable {n l d e : ℕ}

variable (x : Powers n) {w : Word n l} {i : Fin n}

private theorem sum_ends :
    ends (free w) x i = ∑ j, if priority w j = 0 ∧
      height x i < height x j ∧ height x j < height x i + n then 1 else 0 := by
  simp [ends, free, filter_filter, sum_boole]

private theorem sum_starts :
    starts (free w) (raiseAt x i 1) i = ∑ j, if priority w j = 0 ∧
      height x i < height x j ∧ height x j < height x i + n then 1 else 0 := by
  rw [starts, free, filter_filter, sum_boole]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  by_cases hj : j = i
  · subst j
    simp
  · have he : height (raiseAt x i 1) j = height x j := by simp [height, hj]
    rw [height_raise, he]
    omega

theorem score_last (hi : i ∉ Set.range w) :
    score x (snoc w hi) = score x w + ends (free w) x i := by
  have hz := priority_unused.mpr hi
  rw [score, score, sum_ends]
  let d := fun j => if priority w j = 0 ∧ height x i < height x j ∧
    height x j < height x i + n then 1 else 0
  rw [show (∑ j, d j) = ∑ a : Fin n, ∑ j, if a = i then d j else 0 by
    simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  simp only [edge, priority_snoc, d]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · subst b; simp
    · simp only [ite_true, ite_eq_right hb, hz, earlierStep]
      split_ifs <;> omega
  · by_cases hb : b = i
    · subst b
      simp only [ite_true, ite_eq_right ha, hz, earlierStep]
      split_ifs <;> omega
    · simp [ha, hb, earlierStep_lt_iff]

private theorem score_change {α : Type*} [Fintype α] [DecidableEq α] (u v : α → α → ℕ)
    (i : α) (b : α → ℕ)
    (h : ∀ j k, u j k + (if k = i then v j i else 0) =
      v j k + (if j = i then v k i + b k else 0)) :
    (∑ j, ∑ k, u j k) = (∑ j, ∑ k, v j k) + ∑ j, b j := by
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun j _ => sum_congr (s₁ := univ) (s₂ := univ) rfl (fun k _ => h j k))
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at he
  rw [sum_comm (f := fun j k => if j = i then v k i + b k else 0)] at he
  simp [sum_add_distrib] at he
  omega

theorem score_first (hi : i ∉ Set.range w) :
    score x (Fin.Embedding.cons w hi) =
    score (raiseAt x i 1) w + starts (free w) (raiseAt x i 1) i := by
  have hz := priority_unused.mpr hi
  rw [score, score, sum_starts]
  apply score_change _ _ i
  intro j k
  have he (a : Fin n) (ha : a ≠ i) : height (raiseAt x i 1) a = height x a := by
    simp [height, ha]
  have hb := priority_le w k
  have hc := priority_le w j
  simp only [edge, priority_cons, height_raise]
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k; simp
    · simp only [ite_true, ite_eq_right hk, he _ hk, hz, height_raise]
      split_ifs <;> omega
  · by_cases hk : k = i
    · subst k
      simp only [ite_true, ite_eq_right hj, he _ hj, hz, height_raise]
      split_ifs <;> omega
    · simp [hj, hk, he _ hj, he _ hk]

end Plane

end
end CommutingLifts
