import CriticalNullity.Patch

/-! Uniform bounds at every weak limit imply the covering obstruction.
The input boxes may have different masses, including zero. -/

open MeasureTheory Metric Filter Finset
noncomputable section

namespace CriticalNullity

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y]
variable {μ : Measure X} [IsProbabilityMeasure μ] {w d : ℕ → ℝ}
  {k : ℕ → C(Y × Y, ℝ)} {c : ℝ}

lemma Patch.local_integral {n : ℕ} (P : Patch μ d w k n)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c) (L : ℕ) :
    (∫ x in P.core, Real.exp (c * charges μ d w n L x) ∂μ) ≤
      μ.real P.thick * average (partialKernel k L) c P.profile := by
  have hu : Continuous (potential (partialKernel k L) P.profile) :=
    (continuous_potential _).comp (continuous_const.prodMk continuous_id)
  let g : C(Y, ℝ) := ⟨_, ((continuous_const (y := c)).mul hu).rexp⟩
  have hi := (P.law g).1
  calc
    _ ≤ ∫ x in P.core, g (P.loc x) ∂μ :=
      setIntegral_mono_on (charges_exp_integrable hw hc n L).integrableOn
        (hi.mono_set P.included) P.measurable fun x hx =>
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (P.local_bound (hw n) x hx L) hc)
    _ ≤ ∫ x in P.thick, g (P.loc x) ∂μ :=
      setIntegral_mono_set hi (Eventually.of_forall fun _ => Real.exp_nonneg _)
        P.included.eventuallyLE
    _ = _ := (P.law g).2

/-- An arbitrary finite covering by cores at each n. The only overlap
bound needed is for the sum of the masses of the enlargements. -/
structure Atlas (μ : Measure X) (d w : ℕ → ℝ) (k : ℕ → C(Y × Y, ℝ)) (M J : ℝ) where
  size : ℕ → ℕ
  pieces : ∀ n, Fin (size n) → Patch μ d w k n
  covers : ∀ n x, ∃ j, x ∈ (pieces n j).core
  overlap : ∀ n, ∑ j, μ.real (pieces n j).thick ≤ J
  mass : ∀ n j, (pieces n j).profile.1 ≤ M

namespace Atlas

variable {M J B C : ℝ} (T : Atlas μ d w k M J)

def models (n : ℕ) : Set (Profile Y) := Set.range fun j => (T.pieces n j).profile

lemma total (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c) (n L : ℕ) :
    (∫ x, Real.exp (c * charges μ d w n L x) ∂μ) ≤
      ∑ j, μ.real (T.pieces n j).thick *
        average (partialKernel k L) c (T.pieces n j).profile := by
  let f := fun x => Real.exp (c * charges μ d w n L x)
  have hf : Integrable f μ := charges_exp_integrable hw hc n L
  let g := fun j => (T.pieces n j).core.indicator f
  have hi (j) (_ : j ∈ univ) : Integrable (g j) μ :=
    hf.indicator (T.pieces n j).measurable
  have hlo (x : X) : f x ≤ ∑ j, g j x := by
    obtain ⟨j, hj⟩ := T.covers n x
    calc
      _ = g j x := (Set.indicator_of_mem hj f).symm
      _ ≤ _ := by
        have hpos (i) (_ : i ∈ univ) : 0 ≤ g i x :=
          Set.indicator_nonneg (f := f) (fun _ _ => Real.exp_nonneg _) x
        exact single_le_sum hpos (mem_univ j)
  have hs := integral_mono hf (integrable_finset_sum univ hi) hlo
  rw [integral_finset_sum univ hi] at hs
  apply hs.trans
  apply sum_le_sum
  intro j _
  unfold g
  rw [integral_indicator (T.pieces n j).measurable]
  exact (T.pieces n j).local_integral hw hc L

theorem exponential (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c)
    (hlim : ∀ z, Arrives T.models z → 0 < z.1 →
      ∀ L, average (partialKernel k L) c z ≤ B)
    (h1 : 1 ≤ B) (hBC : B < C) :
    ∀ L, ∀ᶠ n in atTop, (∫ x, Real.exp (c * charges μ d w n L x) ∂μ) ≤ J * C := by
  have hm : ∀ n, ∀ z ∈ T.models n, z.1 ∈ Set.Icc 0 M := by
    rintro n _ ⟨j, rfl⟩
    refine ⟨?_, T.mass n j⟩
    rw [(T.pieces n j).scale]
    exact mul_nonneg measureReal_nonneg (hw n)
  intro L
  filter_upwards [transfer_average _ c hm hlim h1 hBC L] with n hn
  apply (T.total hw hc n L).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (T.overlap n)
    ((zero_le_one.trans h1).trans hBC.le))
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (hn _ ⟨j, rfl⟩) measureReal_nonneg

/-- Test any finite Borel covers against the limits along sequences of
patches. A fixed kernel sum is used at a time, then L is arbitrary. -/
theorem obstruction (hw : ∀ i, 0 ≤ w i) (hc : 0 < c)
    (hlim : ∀ z, Arrives T.models z → 0 < z.1 →
      ∀ L, average (partialKernel k L) c z ≤ B)
    (h1 : 1 ≤ B) (hBC : B < C)
    {N : ℕ → ℕ} (P : ∀ i, Cover X (d i) (N i)) (hN : ∀ i, 0 < N i) :
    LateBound (fun i => w i / N i) ((J * C - 1) / c) := by
  apply from_exponential μ P hw hN hc
  intro L
  filter_upwards [T.exponential hw hc.le hlim h1 hBC L] with n hn
  exact ⟨charges_exp_integrable hw hc.le n L, hn⟩

end Atlas

end CriticalNullity
