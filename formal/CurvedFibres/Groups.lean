import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod

/-!
# A short prefix, an arbitrary suffix, and an independent continuation

We work with the integral of the nonnegative band norm. The variable in Ω
can include both the parameter and a fresh tail. No absolute continuity
between the angular distributions of individual groups is used.
-/

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

namespace CurvedFibres

variable {I J K G Ω Θ R : Type*}

def mix (A : Finset I) (p : I → ℝ≥0∞) (F : I → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i ∈ A, p i * F i

theorem mix_mono {A : Finset I} {p : I → ℝ≥0∞} {F H : I → ℝ≥0∞}
    (h : ∀ i ∈ A, F i ≤ H i) : mix A p F ≤ mix A p H :=
  sum_le_sum fun i hi => mul_le_mul_right (h i hi) _

theorem mix_le {A : Finset I} {p : I → ℝ≥0∞} {F : I → ℝ≥0∞} {b : ℝ≥0∞}
    (hp : ∑ i ∈ A, p i = 1) (h : ∀ i ∈ A, F i ≤ b) : mix A p F ≤ b := by
  have hm : mix A p F ≤ mix A p (fun _ => b) := mix_mono h
  rwa [mix, mix, ← Finset.sum_mul, hp, one_mul] at hm

theorem mix_swap (A : Finset I) (p : I → ℝ≥0∞) (B : Finset J) (q : J → ℝ≥0∞)
    (F : I → J → ℝ≥0∞) :
    mix A p (fun i => mix B q (F i)) =
      mix B q (fun j => mix A p (fun i => F i j)) := by
  simp only [mix, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A distinct-tag count, with no division by the probability of a tag. -/
theorem mix_tags [DecidableEq G] (A : Finset I) (p : I → ℝ≥0∞) (tag : I → G)
    (F : I → ℝ≥0∞) (H : G → I → ℝ≥0∞) {b : ℝ≥0∞}
    (h : ∀ i ∈ A, F i ≤ H (tag i) i)
    (hH : ∀ g ∈ A.image tag, mix A p (H g) ≤ b) :
    mix A p F ≤ (A.image tag).card * b := by
  calc
    _ ≤ ∑ i ∈ A, ∑ g ∈ A.image tag, p i * H g i := by
      refine sum_le_sum fun i hi => ?_
      exact (mul_le_mul_right (h i hi) _).trans
        (single_le_sum (f := fun g => p i * H g i)
          (fun _ _ => zero_le _) (mem_image_of_mem tag hi))
    _ ≤ ∑ _g ∈ A.image tag, b := by
      rw [Finset.sum_comm]
      exact sum_le_sum hH
    _ = _ := by rw [sum_const, nsmul_eq_mul]

variable [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- The angle is read on the prefix followed by a new tail. -/
def angleLaw (A : Finset I) (p : I → ℝ≥0∞) (m : Measure Ω) (θ : I → Ω → Θ) :
    Measure Θ :=
  ∑ i ∈ A, p i • m.map (θ i)

theorem mix_angle (A : Finset I) (p : I → ℝ≥0∞) (m : Measure Ω) (θ : I → Ω → Θ)
    (hθ : ∀ i ∈ A, Measurable (θ i)) {U : Θ → ℝ≥0∞} (hU : Measurable U) :
    mix A p (fun i => ∫⁻ a, U (θ i a) ∂m) =
      ∫⁻ t, U t ∂angleLaw A p m θ := by
  rw [angleLaw, lintegral_finset_sum_measure]
  refine sum_congr rfl fun i hi => ?_
  rw [lintegral_smul_measure, lintegral_map hU (hθ i hi)]
  rfl

/-- The suffix law can depend on both the rotation and contraction of the
prefix, encoded together in the tag. The band parameter is tested after fixing
the entire suffix and the inner cut word. Only the prefix tags are counted. -/
theorem grouped_suffix [DecidableEq G]
    (A : Finset I) (p : I → ℝ≥0∞) (tag : I → G)
    (S : G → Finset J) (q : G → J → ℝ≥0∞)
    (V : Finset K) (b : K → ℝ≥0∞)
    (hq : ∀ g ∈ A.image tag, ∑ s ∈ S g, q g s = 1)
    (hb : ∑ v ∈ V, b v = 1)
    (m : Measure Ω) (θ : I → Ω → Θ) (hθ : ∀ i ∈ A, Measurable (θ i))
    (rot : G → J → K → R) (U : R → Θ → ℝ≥0∞) (hU : ∀ r, Measurable (U r))
    (F : I → J → K → Ω → ℝ≥0∞)
    (hF : ∀ i ∈ A, ∀ s ∈ S (tag i), ∀ v ∈ V, ∀ a,
      F i s v a ≤ U (rot (tag i) s v) (θ i a))
    {B : ℝ≥0∞} (hband : ∀ r, ∫⁻ t, U r t ∂angleLaw A p m θ ≤ B) :
    mix A p (fun i => mix (S (tag i)) (q (tag i)) (fun s =>
      mix V b (fun v => ∫⁻ a, F i s v a ∂m))) ≤ (A.image tag).card * B := by
  let H := fun g i => mix (S g) (q g) (fun s => mix V b
    (fun v => ∫⁻ a, U (rot g s v) (θ i a) ∂m))
  refine mix_tags A p tag _ H ?_ ?_
  · intro i hi
    exact mix_mono fun s hs => mix_mono fun v hv =>
      lintegral_mono (hF i hi s hs v hv)
  · intro g hg
    unfold H
    rw [mix_swap]
    refine mix_le (hq g hg) fun s _ => ?_
    rw [mix_swap]
    refine mix_le hb fun v _ => ?_
    rw [mix_angle A p m θ hθ (hU (rot g s v))]
    exact hband _

end CurvedFibres
