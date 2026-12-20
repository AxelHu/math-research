import WeightedSpectrum.FourCut

/-! Uniform samples of distinct paths through a finite product alphabet.
The occupation weights have total mass equal to the number of pieces. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset
open scoped Classical

structure Batch (T : Finset Label) (N : ℕ) where
  samples : Finset (List Label)
  present : samples.Nonempty
  legal : samples ⊆ paths T N

namespace Batch
variable {T : Finset Label} {N : ℕ} (B : Batch T N)

def price (f : Label → ℝ) : ℝ :=
  (∑ w ∈ B.samples, pathCost f w) / B.samples.card

def hits (x : Label) := B.price fun y => if x = y then 1 else 0

theorem size_pos : (0 : ℝ) < B.samples.card :=
  Nat.cast_pos.mpr (card_pos.mpr B.present)

theorem price_constant {f : Label → ℝ} {v : ℝ}
    (h : ∀ w ∈ B.samples, pathCost f w = v) : B.price f = v := by
  rw [price, sum_congr rfl h, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ B.size_pos.ne']

theorem price_le {f : Label → ℝ} {v : ℝ}
    (h : ∀ w ∈ B.samples, pathCost f w ≤ v) : B.price f ≤ v := by
  rw [price, div_le_iff₀ B.size_pos, mul_comm]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

private theorem indicator (x : Label) (w : List Label) :
    pathCost (fun y => if x = y then 1 else 0) w = (w.count x : ℝ) := by
  induction w with
  | nil => simp [pathCost]
  | cons a w ih =>
    rw [pathCost, List.map_cons, List.sum_cons, ← pathCost, ih, List.count_cons]
    by_cases h : x = a
    · simp [h, add_comm]
    · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem hits_nonneg (x : Label) : 0 ≤ B.hits x := by
  unfold hits price
  refine div_nonneg (sum_nonneg fun w _ => ?_) (Nat.cast_nonneg _)
  rw [indicator]
  positivity

theorem hits_pos {w : List Label} (hw : w ∈ B.samples) {x : Label} (hx : x ∈ w) :
    0 < B.hits x := by
  unfold hits price
  refine div_pos (sum_pos' (fun w _ => ?_) ⟨w,hw,?_⟩) B.size_pos
  · rw [indicator]
    positivity
  · rw [indicator]
    exact Nat.cast_pos.mpr (List.count_pos_iff.mpr hx)

private theorem occupation {w : List Label} (hw : ∀ x ∈ w, x ∈ T) (f : Label → ℝ) :
    ∑ x ∈ T, pathCost (fun y => if x = y then 1 else 0) w * f x = pathCost f w := by
  induction w with
  | nil => simp [pathCost]
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have ht := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    simp only [pathCost, List.map_cons, List.sum_cons, add_mul, sum_add_distrib,
      ite_mul, one_mul, zero_mul, sum_ite_eq', if_pos ha]
    exact congrArg (f a + ·) ht

theorem avg (f : Label → ℝ) :
    ∑ x ∈ T, B.hits x * f x = B.price f := by
  simp only [hits, price, div_mul_eq_mul_div, sum_mul]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  exact congrArg (· * (B.samples.card : ℝ)⁻¹)
    (sum_congr rfl fun w hw => occupation (path_spec (B.legal hw)).2 f)

theorem total : ∑ x ∈ T, B.hits x = N := by
  have ha := B.avg (fun _ => 1)
  simp only [mul_one] at ha
  refine ha.trans (B.price_constant fun w hw => ?_)
  rw [pathCost, List.map_const', List.sum_replicate, (path_spec (B.legal hw)).1]
  simp

end Batch
end WeightedSpectrum.Four
