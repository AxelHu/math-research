import DerivativeDecay.LocalLoss
import DerivativeDecay.Partition

/-!
# The damped transfer pair

An arbitrary measurable set of loss can be used when it is separated
from its complement on the scaled path metric. The loss is propagated
before that set is selected.
-/

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory Filter

open scoped Classical

def damp (H : X → ℝ) (S : Set X) (t : ℝ) (x : X) : ℝ :=
  if x ∈ S then (1 - t) * H x else H x

variable {t : ℝ} {H : X → ℝ} {S : Set X}

theorem damp_bounds (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hH : ∀ x, 0 < H x) (x : X) :
    (1 - t) * H x ≤ damp H S t x ∧ damp H S t x ≤ H x := by
  have hle := mul_le_of_le_one_left (hH x).le (by linarith [ht.1] : 1 - t ≤ 1)
  unfold damp
  split
  · exact ⟨le_rfl, hle⟩
  · exact ⟨hle, le_rfl⟩

theorem measurable_damp [MeasurableSpace X] (hH : Measurable H) (hS : MeasurableSet S) :
    Measurable (damp H S t) :=
  Measurable.ite hS (measurable_const.mul hH) hH

theorem integrable_square [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hH : Measurable H) (hg : ∀ x, H x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => H x ^ 2) μ :=
  integrable_of_le_of_le (hH.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun x => pow_le_one₀ (hg x).1 (hg x).2)
    (integrable_const (0 : ℝ)) (integrable_const (1 : ℝ))

namespace Block

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {h : X → ℝ} {F : X → E} (R : T.Regular s A L e)

/-- Only scalar measurability and scalar stationarity are needed. -/
structure Stationary [MeasurableSpace X] (T : Block X J E) (μ : Measure X) : Prop where
  pre : ∀ j, Measurable (T.pre j)
  p : ∀ j, Measurable (fun x => T.p x j)
  preserve : ∀ f : X → ℝ, Measurable f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
    (∫ x, T.average f x ∂μ) = ∫ x, f x ∂μ

omit [Nonempty J] in
theorem Stationary.measurable_rms [MeasurableSpace X] {μ : Measure X}
    (P : T.Stationary μ) (hh : Measurable h) : Measurable (T.rms h) := by
  unfold rms average
  refine Measurable.sqrt (Finset.measurable_sum _ fun j _ => ?_)
  exact (P.p j).mul ((hh.comp (P.pre j)).pow_const 2)

namespace Regular

include R

theorem cut_cone (C : Cone s A h F) (S : Set X)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2))
    (sep : ∀ x y, x ∉ S → y ∈ S → t ≤ s.d x y)
    (loss : ∀ y ∈ S, ‖T.twist F y‖ ≤ (1 - t) * T.rms h y) :
    Cone s A (damp (T.rms h) S t) (T.twist F) := by
  let G := T.rms h
  let g := damp G S t
  have hg : ∀ x, (1 - t) * G x ≤ g x ∧ g x ≤ G x :=
    damp_bounds ht (T.rms_pos C.pos)
  have hp : ∀ x, 0 < g x := fun x => lt_of_lt_of_le
    (mul_pos (by linarith [ht.2]) (T.rms_pos C.pos x)) (hg x).1
  have hhalf : ∀ x, G x ≤ 2 * g x := by
    intro x
    have h := mul_le_mul_of_nonneg_right
      (by linarith [ht.2] : 1 / 2 ≤ 1 - t) (T.rms_pos C.pos x).le
    change 1 / 2 * G x ≤ (1 - t) * G x at h
    linarith [(hg x).1]
  refine ⟨hp, fun x => (hg x).2.trans
    (T.rms_le_one (fun y => ⟨(C.pos y).le, C.unit y⟩) x), ?_, ?_, ?_⟩
  · intro x
    unfold damp
    split
    · exact loss x ‹_›
    · exact T.twist_le_rms C.pos C.bound x
  · intro x y hd
    have hd' := s.nn x y
    have hr : G x ≤ (1 + 4 * s.d x y) * G y :=
      (R.rms_ratio C x y hd).trans (mul_le_mul_of_nonneg_right
        (by linarith [mul_le_of_le_one_left hd' R.small.2]) (T.rms_pos C.pos y).le)
    have hb : (1 + 4 * s.d x y) * G y ≤ (1 + A * s.d x y) * G y :=
      mul_le_mul_of_nonneg_right (by nlinarith [R.wide']) (T.rms_pos C.pos y).le
    change g x ≤ (1 + A * s.d x y) * g y
    by_cases hy : y ∈ S
    · have gy : g y = (1 - t) * G y := if_pos hy
      rw [gy]
      by_cases hx : x ∈ S
      · have gx : g x = (1 - t) * G x := if_pos hx
        rw [gx, mul_left_comm (1 + A * s.d x y)]
        exact mul_le_mul_of_nonneg_left (hr.trans hb) (by linarith [ht.2])
      · refine (hg x).2.trans (hr.trans ?_)
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (T.rms_pos C.pos y).le
        have hwide : 16 * s.d x y ≤ A * s.d x y := mul_le_mul_of_nonneg_right R.wide' hd'
        have hlarge : 8 * s.d x y ≤ A * s.d x y * (1 - t) := by
          nlinarith [mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ A * s.d x y by linarith)]
        linarith [sep x y hx hy]
    · have gy : g y = G y := if_neg hy
      rw [gy]
      exact (hg x).2.trans (hr.trans hb)
  · intro x y hd
    have hd' := s.nn x y
    have hL := R.lip
    have hA := R.wide
    refine (R.twist_osc C x y hd).trans ?_
    change (L + 3) * s.d x y * (G x + G y) ≤ A * s.d x y * (g x + g y)
    calc
      _ ≤ (L + 3) * s.d x y * (2 * (g x + g y)) :=
        mul_le_mul_of_nonneg_left (by linarith [hhalf x, hhalf y]) (by positivity)
      _ = (2 * (L + 3)) * s.d x y * (g x + g y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hd') (add_pos (hp x) (hp y)).le

end Regular

end Block

end
end DerivativeDecay
