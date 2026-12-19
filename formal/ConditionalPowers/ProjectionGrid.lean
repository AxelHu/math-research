import ConditionalPowers.BlockGridGeometry

/-! A deterministic rounded observation need not vary continuously with
the projection. A change by at most one grid unit costs a bounded
amount of entropy, uniformly at every scale. -/
noncomputable section
namespace ConditionalPowers.ProjectionGrid
open MeasureTheory Filter Topology Set Real
open MeasureLabelEntropy EntropyFromLabels EntropyObservations EntropyLower BlockGridGeometry

variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem nonneg {U : Type*} [Fintype U] (f : X → U) : 0 ≤ entropy μ f :=
  Finset.sum_nonneg fun _ _ => sh_nonneg _ measureReal_nonneg measureReal_le_one

theorem compare (F G : X → J → ℝ) (hf : Measurable F) (hg : Measurable G)
    (L M : ℕ) (hb : ∀ x j, |G x j| ≤ (M:ℝ)) (hc : ∀ x, ‖F x-G x‖ ≤ 1) :
    entropy μ (observe L ∘ F) ≤ entropy μ (observe M ∘ G) + log ((5:ℝ)^Fintype.card J) := by
  apply actual_observation_entropy μ _ _ ((observe_measurable M).comp hg)
    ((observe_measurable L).comp hf) (fun w => window L (corner w) 2) (by positivity)
  · intro i
    have hw := window_card L (corner i) 2
    norm_num at hw
    exact_mod_cast hw
  · refine Eventually.of_forall fun x => ?_
    exact observe_mem_window L (F x) _ 2
      ((norm_sub_le_norm_sub_add_norm_sub _ (G x) _).trans
        ((add_le_add (hc x) (corner_close M (G x) (hb x))).trans (by norm_num)))

def info (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (E : X → Z) (B : ℝ) (m : ℕ) (P : Z →L[ℝ] (J → ℝ)) :=
  entropy μ (fun x => observe (gridLimit B m) (exp (m:ℝ) • P (E x)))

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
  [BorelSpace Z] (E : X → Z) (he : Measurable E)

omit [MeasurableSpace X] [DecidableEq J] [MeasurableSpace Z] [BorelSpace Z] in
theorem box {B : ℝ} {P : Z →L[ℝ] (J → ℝ)}
    (hb : ∀ x, ‖P (E x)‖ ≤ B) (m : ℕ) (x : X) (j : J) :
    |(exp (m:ℝ) • P (E x)) j| ≤ (gridLimit B m:ℝ) := by
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ j).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (hb x) (exp_pos _).le).trans (Nat.le_ceil _)

include he in
theorem pointwise {B a d : ℝ} (P : Z →L[ℝ] (J → ℝ))
    (hb : ∀ x, ‖P (E x)‖ ≤ B) (ha : 0 ≤ a) (had : a < d)
    (hd : FibreMeasure.exactLocal ((μ.map E).map P) d) :
    ∀ᶠ m : ℕ in atTop, a*m ≤ info μ Z E B m P := by
  have hm := P.continuous.measurable.comp he
  rw [Measure.map_map P.continuous.measurable he] at hd
  haveI := Measure.isProbabilityMeasure_map (μ:=μ) hm.aemeasurable
  have hbox : ∀ᵐ y ∂μ.map (P ∘ E), ∀ j, |y j| ≤ B := by
    have h : ∀ᵐ y ∂μ.map (P ∘ E), ‖y‖ ≤ B :=
      (ae_map_iff hm.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
        (Eventually.of_forall hb)
    exact h.mono fun y hy j => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm y j).trans hy
  filter_upwards [grid_entropy_rate _ ha had hd hbox] with m h
  change a*m ≤ entropy (μ.map (P ∘ E)) (gridObservation B m) at h
  rw [entropy_map_observation _ _ _ hm (grid_measurable _ _)] at h
  exact h

end ConditionalPowers.ProjectionGrid
