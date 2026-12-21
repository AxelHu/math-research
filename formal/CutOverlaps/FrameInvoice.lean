import CutOverlaps.FrameTotals

/-! All physical shifts together. Apart from explicit fixed charges,
only averages of the two conditional entropy costs remain. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open MeasureTheory Real Cells Transfer
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (a : Pace (Fintype.card K)) (t : ℕ) (x : Samples p)

variable (P : Measure (Samples p)) [IsProbabilityMeasure P] (T : ℕ)

def allocation (e g : ℕ → Samples p → ℝ) :=
  buffer m a.span + a.span*excess p P + (exp 1-1) *
    ((T:ℝ)*a.fixed + w.invoice p a P T e + a.r*w.invoice p a P T g) /
      (a.weight*a.q)

theorem mean_bound [Nonempty K] (law : Predict.marginals p P)
    {e g : ℕ → Samples p → ℝ}
    (h : ∀ t < T, ∀ x, w.interior p a.span t x → w.due p θ a t x (e t x) (g t x)) :
    w.meanCount p θ a.η P T ≤ w.allocation p a P T e g := by
  have den : 0 < a.weight*(a.q:ℝ) := mul_pos a.positive (Nat.cast_pos.mpr a.blocks)
  have b := mul_le_mul_of_nonneg_left (w.below p θ a P T law) a.positive.le
  have c : 0 ≤ exp 1-1 := Predict.slope_nn
  have d := mul_le_mul_of_nonneg_left (w.above p θ a P T h) c
  rw [allocation,←sub_le_iff_le_add',le_div_iff₀ den]
  linarith only [b,d]

theorem count_point (η : ℝ) :
    ((w.expensive p η T x).card:ℝ) ≤ ∑ θ, w.levelCount p θ η x T := by
  unfold levelCount expensive
  rw [sum_comm]
  have eq : (((range T).filter fun k => ∃ θ, η ≤ ∑ i, w.rate p θ k i x).card:ℝ) =
      ∑ k ∈ range T, if ∃ θ, η ≤ ∑ i, w.rate p θ k i x then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [eq]
  refine sum_le_sum fun k _ => ?_
  split
  · rename_i h
    obtain ⟨θ,hθ⟩ := h
    have a : w.hit p θ η k x = 1 :=
      if_pos (show x ∈ (w.gate p θ η k)ᶜ from not_lt.mpr hθ)
    exact a.ge.trans (single_le_sum (f := fun θ => w.hit p θ η k x)
      (fun θ _ => (w.hit_unit p θ η k x).1) (mem_univ θ))
  exact sum_nonneg fun θ _ => (w.hit_unit p θ η k x).1

theorem all_prices [Nonempty K] (law : Predict.marginals p P)
    {e g : (K → Fin 3) → ℕ → Samples p → ℝ}
    (h : ∀ θ, ∀ t < T, ∀ x, w.interior p a.span t x →
      w.due p θ a t x (e θ t x) (g θ t x)) :
    w.count p P a.η T ≤ ∑ θ, w.allocation p a P T (e θ) (g θ) := by
  have b : w.count p P a.η T ≤ ∫ x, ∑ θ, w.levelCount p θ a.η x T ∂P :=
    integral_mono Integrable.of_finite Integrable.of_finite (fun x => w.count_point p x T a.η)
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)] at b
  exact b.trans (sum_le_sum fun θ _ => w.mean_bound p θ a P T law (h θ))

end CutOverlaps.Dictionary.Frames
