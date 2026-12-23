import CutOverlaps.HistoryPosteriorPrice

/-! Coordinates that are determined by the coarse labels incur no
coding overhead, even when the target vector has dependent entries. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

variable [Fintype I]

def mask (s : Finset I) (a : ℝ) (u w : I → A) :=
  ∏ i, mismatch (if i ∈ s then a else 0) (u i) (w i)

theorem columns [Fintype A] (s : Finset I) (a : ℝ) (w : I → A) :
    ∑ u, mask s a u w = (1 + ((Fintype.card A:ℝ)-1)*a)^s.card := by
  have eq (i : I) :
      ∑ u, mismatch (if i ∈ s then a else 0) u (w i) =
        if i ∈ s then 1 + ((Fintype.card A:ℝ)-1)*a else 1 := by
    rw [mismatch_sum]
    split <;> simp
  have h := Fintype.prod_sum (κ := fun _ : I => A)
    (fun i u => mismatch (if i ∈ s then a else 0) u (w i))
  rw [←show _ = ∑ u, mask s a u w from h]
  simp only [eq,prod_ite,prod_const]
  simp

theorem mask_eq {s : Finset I} (a : ℝ) {u w : I → A}
    (known : ∀ i ∉ s, u i = w i) : mask s a u w = a ^ hamming u w := by
  rw [←mismatch_prod]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · rw [if_pos hi]
  · simp only [mismatch,if_pos (known i hi)]

theorem tolerance_multiple (a : ℝ) (k : ℕ) :
    tolerance (a*k) = tolerance a ^ k := by
  rw [tolerance,tolerance,←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),neg_mul]

end CutOverlaps.History.Posterior
