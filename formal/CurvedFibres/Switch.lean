import CurvedFibres.Cuts
import CurvedFibres.Posterior

/-!
# Switching weights on shrinking cuts

The outer law samples the cylinder and the inner law supplies the density.
The mean is taken under the outer law. This order is essential even when the
two laws on addresses are mutually singular.
-/

open MeasureTheory Filter Set Topology Metric TopologicalSpace
open scoped ENNReal

namespace CurvedFibres.Cuts

variable {Ω ι X Y : Type*} [MeasurableSpace Ω] [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {T : Cuts Ω ι} {P Q : Measure Ω} {x : Ω → X} {Z : Ω → Y} {L : Measure Y}

theorem Fits.eventually_in (hx : T.Fits x) {U : Set X} (hU : IsOpen U)
    {a : Ω} (ha : x a ∈ U) :
    ∀ᶠ n in atTop, T.cell n (T.label n a) ⊆ x ⁻¹' U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ ha
  filter_upwards [(T.shrink a).eventually (gt_mem_nhds hε)] with n hn
  intro b hb
  exact hball (mem_ball.mpr ((hx n a b hb).trans_lt hn))

variable [IsFiniteMeasure Q]

/-- A null output test on an open source window is null on every sufficiently
deep cell through a point of the window. The new conditional law therefore
puts full mass on the complement in the corresponding output ball. -/
theorem Densities.cell_full (D : T.Densities Q Z L) (hz : T.Fits Z)
    {A : Set Ω} {E : Set Y} (hE : MeasurableSet E) (hzero : Q (Z ⁻¹' E ∩ A) = 0)
    {n : ℕ} {a : Ω} (hsub : T.cell n (T.label n a) ⊆ A) :
    1 ≤ ∫⁻ y in Eᶜ ∩ closedBall (Z a) (T.radius n (T.label n a)),
      D.g n (T.label n a) y ∂L := by
  let C := T.cell n (T.label n a)
  let B := closedBall (Z a) (T.radius n (T.label n a))
  have hCB : C ⊆ Z ⁻¹' B := fun b hb => mem_closedBall.mpr (hz n a b hb)
  have hCE : Q (C ∩ Z ⁻¹' E) = 0 :=
    measure_mono_null (show C ∩ Z ⁻¹' E ⊆ Z ⁻¹' E ∩ A from
      fun _ hb => ⟨hb.2, hsub hb.1⟩) hzero
  have hcomp : C \ (Z ⁻¹' E) ⊆ C ∩ Z ⁻¹' (Eᶜ ∩ B) :=
    fun _ hb => ⟨hb.1, hb.2, hCB hb.1⟩
  apply (ENNReal.mul_le_mul_iff_right (D.positive n a).ne' (measure_ne_top Q _)).mp
  rw [mul_one, ← D.law n (T.label n a) (hE.compl.inter measurableSet_closedBall)]
  exact (measure_diff_null' hCE).symm.le.trans (measure_mono hcomp)

variable [ProperSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  [IsLocallyFiniteMeasure L] [L.IsOpenPosMeasure]

/-- One-sided transfer on every open window. This form only needs the
almost sure finite liminf that follows from an averaged estimate. -/
theorem Densities.transfer (D : T.Densities Q Z L) (hx : T.Fits x)
    (hz : T.Fits Z) (hZ : Measurable Z) (hac : P.map Z ≪ L)
    {p : ℝ} (hp : 1 < p)
    (hm : ∀ᵐ a ∂P, liminf (fun n =>
      scaledMoment L p (T.radius n (T.label n a)) (D.g n (T.label n a))) atTop < ∞)
    {U : Set X} (hU : IsOpen U) {E : Set Y} (hE : MeasurableSet E)
    (h0 : Q (Z ⁻¹' E ∩ x ⁻¹' U) = 0) : P (Z ⁻¹' E ∩ x ⁻¹' U) = 0 := by
  have hdens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet L hE.compl
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hm, ae_of_ae_map hZ.aemeasurable (hac.ae_le hdens)] with a ha hd
  intro hmem
  have he : Z a ∈ E := hmem.1
  have hu : x a ∈ U := hmem.2
  rw [indicator_of_notMem (show Z a ∉ Eᶜ from not_not.mpr he)] at hd
  have hr : Tendsto (fun n => T.radius n (T.label n a)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨T.shrink a, Eventually.of_forall fun n => T.pos n a⟩
  refine not_vanishing_ratio (sub_pos.mpr hp) ha (hd.comp hr) ?_
  filter_upwards [hx.eventually_in hU hu] with n hn
  exact one_le_scaledMoment_mul hp (D.measurable n (T.label n a))
    (L.measure_pos_of_mem_nhds (closedBall_mem_nhds (Z a) (T.pos n a))).ne'
    measure_closedBall_lt_top.ne (D.cell_full hz hE h0 hn)

variable [MeasurableSpace X] [OpensMeasurableSpace X]

theorem Densities.tests_of_mean (D : T.Densities Q Z L) (hx : T.Fits x)
    (hz : T.Fits Z) (hX : Measurable x) (hZ : Measurable Z)
    (hac : P.map Z ≪ L) {p : ℝ} (hp : 1 < p)
    {C : ℝ≥0∞} (hC : C < ∞) (hm : ∀ n, D.mean P p n ≤ C) :
    OpenTests (P.map fun a => (Z a, x a)) (Q.map fun a => (Z a, x a)) := by
  intro U hU E hE hzero
  rw [Measure.map_apply (hZ.prodMk hX) (hE.prod hU.measurableSet)] at hzero ⊢
  exact D.transfer hx hz hZ hac hp (D.finite_liminf hC hm) hU hE hzero

variable [IsFiniteMeasure P] [SecondCountableTopology X] [StandardBorelSpace X]
  [Nonempty X]

/-- From both switched cut estimates to equivalent observations and equal
posterior supports. Neither conclusion is assumed, even at the initial cut. -/
theorem compare (D : T.Densities Q Z L) (D' : T.Densities P Z L)
    (hx : T.Fits x) (hz : T.Fits Z) (hX : Measurable x) (hZ : Measurable Z)
    {p p' : ℝ} (hp : 1 < p) (hp' : 1 < p')
    {C C' : ℝ≥0∞} (hC : C < ∞) (hC' : C' < ∞)
    (hm : ∀ n, D.mean P p n ≤ C) (hm' : ∀ n, D'.mean Q p' n ≤ C') :
    P.map Z ≪ Q.map Z ∧ Q.map Z ≪ P.map Z ∧
    ∀ᵐ z ∂P.map Z, ((P.map fun a => (Z a, x a)).condKernel z).support =
                    ((Q.map fun a => (Z a, x a)).condKernel z).support := by
  have h := D.tests_of_mean hx hz hX hZ (D'.map_ac hZ) hp hC hm
  have h' := D'.tests_of_mean hx hz hX hZ (D.map_ac hZ) hp' hC' hm'
  have ha := h.fst_ac
  have hb := h'.fst_ac
  have hs := support_eq_of_openTests h h'
  have heq (R : Measure Ω) : (R.map fun a => (Z a, x a)).fst = R.map Z :=
    Measure.map_map measurable_fst (hZ.prodMk hX)
  rw [heq, heq] at ha hb
  rw [heq] at hs
  exact ⟨ha, hb, hs⟩

end CurvedFibres.Cuts
