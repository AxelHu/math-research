import CurvedFibres.Energy

/-!
# Finite cuts of the coding space

A cut has a finite list of labels at each scale. It need not be nested.
Two observables may share these cuts even if neither is injective.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal

noncomputable section

namespace CurvedFibres

structure Cuts (Ω ι : Type*) [MeasurableSpace Ω] where
  words : ℕ → Finset ι
  label : ℕ → Ω → ι
  mem : ∀ n a, label n a ∈ words n
  meas : ∀ n w, MeasurableSet {a | label n a = w}
  radius : ℕ → ι → ℝ
  pos : ∀ n a, 0 < radius n (label n a)
  shrink : ∀ a, Tendsto (fun n => radius n (label n a)) atTop (𝓝 0)

namespace Cuts

variable {Ω ι X Y : Type*} [MeasurableSpace Ω] (T : Cuts Ω ι)

def cell (n : ℕ) (w : ι) : Set Ω := {a | T.label n a = w}

def Fits [MetricSpace X] (x : Ω → X) : Prop :=
  ∀ n a b, T.label n b = T.label n a →
    dist (x b) (x a) ≤ T.radius n (T.label n a)

theorem expand (n : ℕ) (F : ι → ℝ≥0∞) :
    (fun a => F (T.label n a)) =
      fun a => ∑ w ∈ T.words n, (T.cell n w).indicator (fun _ => F w) a := by
  funext a
  rw [Finset.sum_eq_single_of_mem (T.label n a) (T.mem n a)]
  · exact (indicator_of_mem (show a ∈ T.cell n (T.label n a) from rfl)
      (fun _ => F (T.label n a))).symm
  · intro w _ hw
    exact indicator_of_notMem (show a ∉ T.cell n w from Ne.symm hw) _

theorem measurable_label_value (n : ℕ) (F : ι → ℝ≥0∞) :
    Measurable fun a => F (T.label n a) := by
  rw [T.expand n F]
  exact Finset.measurable_sum _ fun w _ => measurable_const.indicator (T.meas n w)

/-- The outer weights in the switched estimate are the original cylinder masses. -/
theorem lintegral_label_value (P : Measure Ω) (n : ℕ) (F : ι → ℝ≥0∞) :
    (∫⁻ a, F (T.label n a) ∂P) = ∑ w ∈ T.words n, P (T.cell n w) * F w := by
  rw [T.expand n F, lintegral_finset_sum (T.words n)
    (f := fun w => (T.cell n w).indicator (fun _ => F w)) (fun w _ =>
    measurable_const.indicator (T.meas n w))]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [lintegral_indicator_const (show MeasurableSet (T.cell n w) from T.meas n w), mul_comm]

variable [MeasurableSpace Y] {P Q : Measure Ω} {Z : Ω → Y} {L : Measure Y}

/-- Densities of the observation under the law conditioned on each cut cell.
Strict positivity is required only for labels that actually occur. -/
structure Densities (Q : Measure Ω) (Z : Ω → Y) (L : Measure Y) where
  g : ℕ → ι → Y → ℝ≥0∞
  positive : ∀ n a, 0 < Q (T.cell n (T.label n a))
  measurable : ∀ n w, Measurable (g n w)
  law : ∀ n w, ∀ ⦃E : Set Y⦄, MeasurableSet E →
    Q (T.cell n w ∩ Z ⁻¹' E) = Q (T.cell n w) * ∫⁻ y in E, g n w y ∂L

variable {T}

/-- Absolute continuity of the original projection follows already at one cut. -/
theorem Densities.map_ac (D : T.Densities Q Z L) (hZ : Measurable Z) : Q.map Z ≪ L := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro E hE h0
  rw [Measure.map_apply hZ hE]
  have hcover : Z ⁻¹' E ⊆ ⋃ w ∈ T.words 0, T.cell 0 w ∩ Z ⁻¹' E := by
    intro a ha
    exact mem_iUnion₂.mpr ⟨T.label 0 a, T.mem 0 a, rfl, ha⟩
  refine measure_mono_null hcover ((measure_biUnion_null_iff (T.words 0).countable_toSet).2 ?_)
  intro w _
  rw [D.law 0 w hE, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure, mul_zero]

variable [MetricSpace Y]

/-- The moment of the inner law, averaged with the outer law. -/
def Densities.mean (D : T.Densities Q Z L) (P : Measure Ω) (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑ w ∈ T.words n, P (T.cell n w) * scaledMoment L p (T.radius n w) (D.g n w)

/-- Fatou for the actual weighted sums on the cuts. -/
theorem Densities.finite_liminf (D : T.Densities Q Z L) {p : ℝ}
    {C : ℝ≥0∞} (hC : C < ∞) (h : ∀ n, D.mean P p n ≤ C) :
    ∀ᵐ a ∂P, liminf (fun n =>
      scaledMoment L p (T.radius n (T.label n a)) (D.g n (T.label n a))) atTop < ∞ := by
  let F (n : ℕ) (w : ι) := scaledMoment L p (T.radius n w) (D.g n w)
  refine ae_liminf_lt_top (fun n => T.measurable_label_value n (F n)) hC ?_
  intro n
  change (∫⁻ a, F n (T.label n a) ∂P) ≤ C
  rw [T.lintegral_label_value P n (F n)]
  exact h n

end Cuts

end CurvedFibres
