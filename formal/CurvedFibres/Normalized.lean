import CurvedFibres.Rescale

/-!
# Image comparison from the normalized estimates at the cut

The scale and the translation are those used to normalize the observation
inside each cylinder. A common radius R bounds the oscillations on the
source and observation sides in these units.
-/

open MeasureTheory Metric TopologicalSpace Set
open scoped ENNReal

noncomputable section

namespace CurvedFibres.Cuts

variable {Ω ι A X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  (T : Cuts Ω ι)

/-- The normalized cylinder law in Section 5, stated before undoing
translations and dilations. -/
structure Normalized (Q : Measure Ω) (Z : Ω → Y) (L : Measure Y)
    (scale : ℕ → ι → ℝ) (R : ℝ) where
  b : ℕ → ι → Y
  g : ℕ → ι → Y → ℝ≥0∞
  scale_pos : ∀ n w, 0 < scale n w
  radius : ∀ n w, T.radius n w = scale n w * R
  positive : ∀ n a, 0 < Q (T.cell n (T.label n a))
  measurable : ∀ n w, Measurable (g n w)
  law : ∀ n w, ∀ ⦃E : Set Y⦄, MeasurableSet E →
    Q (T.cell n w ∩ {a | (scale n w)⁻¹ • (Z a - b n w) ∈ E}) =
      Q (T.cell n w) * ∫⁻ y in E, g n w y ∂L

variable {T} {P Q : Measure Ω} {σ : Measure A} {L : Measure Y}
  {scale : ℕ → ι → ℝ} {R : ℝ}

def Normalized.mean {Z : Ω → Y} (D : T.Normalized Q Z L scale R)
    (P : Measure Ω) (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑ w ∈ T.words n, P (T.cell n w) * ∫⁻ y, D.g n w y ^ p ∂L

variable [FiniteDimensional ℝ Y] [BorelSpace Y] [L.IsAddHaarMeasure]

def Normalized.actual {Z : Ω → Y} (D : T.Normalized Q Z L scale R) :
    T.Densities Q Z L where
  g n w := inflate (D.b n w) (scale n w) (D.g n w)
  positive := D.positive
  measurable n w := measurable_inflate _ _ (D.measurable n w)
  law := by
    intro n w E hE
    have hmap : Measurable fun y => D.b n w + scale n w • y :=
      measurable_const.add (measurable_const_smul _)
    rw [setLIntegral_inflate _ (D.scale_pos n w) (D.measurable n w) hE,
      ← D.law n w (hmap hE)]
    simp only [mem_preimage, smul_inv_smul₀ (D.scale_pos n w).ne',
      add_sub_cancel]
    rfl

theorem Normalized.actual_mean {Z : Ω → Y} (D : T.Normalized Q Z L scale R)
    (P : Measure Ω) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    D.actual.mean P p n = D.mean P p n * L (closedBall 0 R) ^ (p - 1) := by
  rw [Densities.mean, Normalized.mean, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  change P _ * scaledMoment L p _ (inflate _ _ _) = _
  rw [D.radius, scaledMoment_inflate _ (D.scale_pos n w) hp _ (D.measurable n w),
    mul_assoc]

variable {Z : A → Ω → Y}

theorem Normalized.measurable_actual (D : ∀ t, T.Normalized Q (Z t) L scale R)
    (hb : ∀ n w, Measurable fun t => (D t).b n w)
    (hg : ∀ n w, Measurable fun u : A × Y => (D u.1).g n w u.2)
    (n : ℕ) (w : ι) : Measurable fun u : A × Y => (D u.1).actual.g n w u.2 := by
  change Measurable fun u : A × Y => (jac Y (scale n w))⁻¹ *
    (D u.1).g n w ((scale n w)⁻¹ • (u.2 - (D u.1).b n w))
  have ht : Measurable fun u : A × Y => (scale n w)⁻¹ • (u.2 - (D u.1).b n w) :=
    (measurable_snd.sub ((hb n w).comp measurable_fst)).const_smul _
  exact measurable_const.mul ((hg n w).comp (measurable_fst.prodMk ht))

theorem Normalized.bound_actual (D : ∀ t, T.Normalized Q (Z t) L scale R)
    (hg : ∀ n w, Measurable fun u : A × Y => (D u.1).g n w u.2)
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞}
    (hm : ∀ n, ∫⁻ t, (D t).mean P p n ∂σ ≤ C) (n : ℕ) :
    ∫⁻ t, (D t).actual.mean P p n ∂σ ≤ C * L (closedBall 0 R) ^ (p - 1) := by
  have hf : Measurable fun t => (D t).mean P p n :=
    Finset.measurable_sum _ fun w _ =>
      measurable_const.mul ((hg n w).pow_const p).lintegral_prod_right'
  simp only [Normalized.actual_mean _ _ hp]
  rw [lintegral_mul_const _ hf]
  exact mul_le_mul_left (hm n) _

variable [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X]
  [IsFiniteMeasure P] [IsFiniteMeasure Q] {x : Ω → X}

/-- Sections 5–6. The input estimates are averages of p-moments of
the normalized densities, using the opposite measure's word probabilities.
Both image equivalence and the equality of conditional supports follow. -/
theorem compare_normalized_ae (D : ∀ t, T.Normalized Q (Z t) L scale R)
    (D' : ∀ t, T.Normalized P (Z t) L scale R)
    (hb : ∀ n w, Measurable fun t => (D t).b n w)
    (hb' : ∀ n w, Measurable fun t => (D' t).b n w)
    (hg : ∀ n w, Measurable fun u : A × Y => (D u.1).g n w u.2)
    (hg' : ∀ n w, Measurable fun u : A × Y => (D' u.1).g n w u.2)
    (hx : T.Fits x) (hz : ∀ t, T.Fits (Z t))
    (hX : Measurable x) (hZ : ∀ t, Measurable (Z t))
    {p p' : ℝ} (hp : 1 < p) (hp' : 1 < p')
    {C C' : ℝ≥0∞} (hC : C < ∞) (hC' : C' < ∞)
    (hm : ∀ n, ∫⁻ t, (D t).mean P p n ∂σ ≤ C)
    (hm' : ∀ n, ∫⁻ t, (D' t).mean Q p' n ∂σ ≤ C') :
    ∀ᵐ t ∂σ, P.map (Z t) ≪ Q.map (Z t) ∧ Q.map (Z t) ≪ P.map (Z t) ∧
    ∀ᵐ z ∂P.map (Z t), ((P.map fun a => (Z t a, x a)).condKernel z).support =
                    ((Q.map fun a => (Z t a, x a)).condKernel z).support := by
  refine compare_ae (fun t => (D t).actual) (fun t => (D' t).actual)
    (Normalized.measurable_actual D hb hg) (Normalized.measurable_actual D' hb' hg')
    hx hz hX hZ hp hp' ?_ ?_
    (Normalized.bound_actual D hg hp hm) (Normalized.bound_actual D' hg' hp' hm')
  · exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC.ne
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp.le) measure_closedBall_lt_top.ne))
  · exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC'.ne
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp'.le) measure_closedBall_lt_top.ne))

end CurvedFibres.Cuts
