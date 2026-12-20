import QuarterGap.Cells

/-! A single independent parameter is averaged across all collision shells. -/

noncomputable section

namespace QuarterGap

open Finset Real

variable {A B J : Type*} [Fintype A] [Fintype B] [DecidableEq J]

def hit (M : Law B) (D : A → ℕ) (Z : B → A → J) (a b : A) :=
  M.weight (univ.filter fun m => (D b,Z m b) = (D a,Z m a))

def candidates (D : A → ℕ) (Z : B → A → J)
    (a : A) (s : A → ℕ) (i : ℕ) : Finset A :=
  univ.filter fun b => s b = i ∧ D b = D a ∧ ∃ m, Z m b = Z m a

def coincidence (P : Law A) (M : Law B) (D : A → ℕ) (Z : B → A → J) (a : A) :=
  M.avg fun m => P.mass (fun b => (D b,Z m b)) (D a,Z m a)

theorem coincidence_eq (P : Law A) (M : Law B) (D : A → ℕ) (Z : B → A → J) (a : A) :
    coincidence P M D Z a = ∑ b, P.p b * hit M D Z a b := by
  simp only [coincidence,Law.avg,Law.mass,hit,Law.weight,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun m _ => ?_
  split
  · exact mul_comm _ _
  · simp

theorem group_hits (P : Law A) (M : Law B) (D : A → ℕ) (Z : B → A → J)
    (a : A) (s : A → ℕ) (i : ℕ) {u : ℝ}
    (hu : ∀ b ∈ candidates D Z a s i, hit M D Z a b ≤ u) :
    (∑ b ∈ univ with s b = i, P.p b * hit M D Z a b) ≤
      u * P.weight (candidates D Z a s i) := by
  have hs : candidates D Z a s i =
      (univ.filter fun b => s b = i).filter (fun b => D b = D a ∧ ∃ m, Z m b = Z m a) := by
    ext b
    simp [candidates]
  have he : (∑ b ∈ candidates D Z a s i, P.p b * hit M D Z a b) =
      ∑ b ∈ univ with s b = i, P.p b * hit M D Z a b := by
    rw [hs]
    apply sum_filter_of_ne
    intro b _ hh
    by_contra hc
    have hn : ∀ m, (D b,Z m b) ≠ (D a,Z m a) := by
      intro m heq
      have h := Prod.mk.inj heq
      exact hc ⟨h.1,m,h.2⟩
    apply hh
    simp only [hit,Law.weight,sum_filter,if_neg (hn _),sum_const_zero,mul_zero]
  rw [← he,Law.weight,mul_sum]
  refine sum_le_sum fun b hb => ?_
  rw [mul_comm u]
  exact mul_le_mul_of_nonneg_left (hu b hb) (P.pos b).le

theorem collision_sum (P : Law A) (M : Law B) (D : A → ℕ)
    (Z : B → A → J) (a : A) (s : A → ℕ) (k : ℕ) (hs : ∀ b, s b ≤ k)
    {u : ℕ → ℝ} {v : ℝ}
    (hu : ∀ i ≤ k, ∀ b ∈ candidates D Z a s i, hit M D Z a b ≤ u i)
    (hv : ∀ i ≤ k, u i * P.weight (candidates D Z a s i) ≤ v) :
    coincidence P M D Z a ≤ (k+1 : ℝ) * v := by
  rw [coincidence_eq,← sum_fiberwise_of_maps_to (t := range (k+1))
    (fun b _ => mem_range.mpr (Nat.lt_succ_of_le (hs b)))]
  calc
    _ ≤ ∑ _i ∈ range (k+1), v := by
      refine sum_le_sum ?_
      intro i hi
      have hl := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (group_hits P M D Z a s i (hu i hl)).trans (hv i hl)
    _ = _ := by simp

end QuarterGap
