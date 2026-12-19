import JointCap.GridTubeClosed

/-! One probability for an entire neighbourhood of observations,
obtained from probabilities that work up to a finite horizon. -/

noncomputable section

open MeasureTheory Filter Real

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace V]

/-- Every real time up to the cutoff uses the same probability.
Negative times account for radii larger than one. -/
def RootTubeTruncation (μ : Measure V) (X : Set V) (P : V →L[ℝ] Y)
    (η q v C L : ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : Measure V, IsProbabilityMeasure m ∧ (∀ᵐ x ∂m, x ∈ X) ∧
    ∀ F : V → Y, Near X P F η → ∀ (y : Y) (t : ℝ), t ≤ n →
      m.real (Tube X F y (exp (-t))) ≤
        C * (μ.real (Tube X F y (L * exp (-t)))) ^ q * (exp (-t)) ^ ((1 - q) * v)

def RootTubeLaw (μ : Measure V) (X : Set V) (P : V →L[ℝ] Y)
    (η q v C L : ℝ) : Prop :=
  ∃ ν : Measure V, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ X) ∧
    ∀ F : V → Y, Near X P F η → ∀ y : Y, ∀ r > 0,
      ν.real (Tube X F y r) ≤ C * (μ.real (Tube X F y (L * r))) ^ q * r ^ ((1 - q) * v)

variable {μ : Measure V} [IsFiniteMeasure μ] {X : Set V}
  {P Q : V →L[ℝ] Y} {η q v C L δ D M : ℝ}

theorem tube_limit_root [BorelSpace V] (hX : IsCompact X) (hL : 0 < L) (hq : 0 ≤ q)
    (h : RootTubeTruncation μ X P η q v C L) :
    RootTubeLaw μ X P η q v C L := by
  unfold RootTubeTruncation at h
  choose m hp hs hb using h
  obtain ⟨ν, hν, hνX, hu⟩ := tube_limit_closed (Y := Y) (μ := μ) hX m hp hs C L q v hL hq
  refine ⟨ν, hν, hνX, ?_⟩
  intro F hF y
  apply hu F hF.cont y
  intro r hr
  obtain ⟨N, hN⟩ := exists_nat_gt (-log r)
  filter_upwards [eventually_ge_atTop N] with n hn
  have ht : -log r ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
  simpa only [neg_neg, exp_log hr] using hb n F hF y _ ht

theorem RootTubeLaw.relax (h : RootTubeLaw μ X P η q v C L)
    (hq : 0 ≤ q) (hd : δ + dist Q P ≤ η) (hc : C ≤ D) (hD : 0 ≤ D) (hl : L ≤ M) :
    RootTubeLaw μ X Q δ q v D M := by
  obtain ⟨ν, hν, hνX, hu⟩ := h
  refine ⟨ν, hν, hνX, ?_⟩
  intro F hF y r hr
  have hsub : Tube X F y (L * r) ⊆ Tube X F y (M * r) :=
    fun _ hx => ⟨hx.1, Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hl hr.le) hx.2⟩
  have hm := measureReal_mono (μ := μ) hsub
  exact (hu F (hF.relax hd) y r hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc (Real.rpow_le_rpow measureReal_nonneg hm hq)
      (Real.rpow_nonneg measureReal_nonneg _) hD) (Real.rpow_nonneg hr.le _))

end JointCap
