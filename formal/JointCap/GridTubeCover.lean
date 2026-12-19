import JointCap.GridTubeRoot
import JointCap.CompactBlocks

/-! Compactness in the space of roots. Each selected probability
controls an entire neighbourhood at once, including every radius. -/

noncomputable section

open MeasureTheory

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace V]
  {μ : Measure V} {K : Set (V →L[ℝ] Y)} {X : Set V} {η δ q v C L : ℝ}

/-- A finite net of roots with one probability for the full doubled
neighbourhood at each net point. -/
def FiniteTubeLaws (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (δ q v C L : ℝ) : Prop :=
  ∃ s : Finset (V →L[ℝ] Y), (∀ P ∈ s, P ∈ K) ∧
    ∃ ν : ↥s → Measure V,
      (∀ i, IsProbabilityMeasure (ν i) ∧ (∀ᵐ x ∂ν i, x ∈ X) ∧
        ∀ F : V → Y, Near X i.val F (δ + δ) → ∀ y : Y, ∀ r > 0,
          (ν i).real (Tube X F y r) ≤
            C * (μ.real (Tube X F y (L * r))) ^ q * r ^ ((1 - q) * v)) ∧
      ∀ P ∈ K, ∃ i : ↥s, dist P i.val < δ

/-- The index can be chosen before the perturbation, centre and radius. -/
theorem FiniteTubeLaws.neighbourhoods (h : FiniteTubeLaws μ K X δ q v C L) :
    ∃ s : Finset (V →L[ℝ] Y), (∀ P ∈ s, P ∈ K) ∧
      ∃ ν : ↥s → Measure V,
        (∀ i, IsProbabilityMeasure (ν i) ∧ (∀ᵐ x ∂ν i, x ∈ X)) ∧
        ∀ P ∈ K, ∃ i : ↥s, dist P i.val < δ ∧
          ∀ F : V → Y, Near X P F δ → ∀ y : Y, ∀ r > 0,
            (ν i).real (Tube X F y r) ≤
              C * (μ.real (Tube X F y (L * r))) ^ q * r ^ ((1 - q) * v) := by
  obtain ⟨s, hs, ν, hν, hnet⟩ := h
  refine ⟨s, hs, ν, fun i => ⟨(hν i).1, (hν i).2.1⟩, ?_⟩
  intro P hp
  obtain ⟨i, hi⟩ := hnet P hp
  exact ⟨i, hi, fun F hF => (hν i).2.2 F (hF.relax (add_le_add le_rfl hi.le))⟩

theorem finite_tube_laws_of_common (hK : IsCompact K) (hη : 0 < η)
    (h : ∀ P ∈ K, RootTubeLaw μ X P η q v C L) :
    FiniteTubeLaws μ K X (η / 2) q v C L := by
  obtain ⟨s, hs, hnet⟩ := roots_exist hK (half_pos hη)
  have hl (i : ↥s) : RootTubeLaw μ X i.val (η / 2 + η / 2) q v C L := by
    rw [add_halves]
    exact h i.val (hs i.val i.property)
  unfold RootTubeLaw at hl
  choose ν hp hx hu using hl
  refine ⟨s, hs, ν, fun i => ⟨hp i, hx i, hu i⟩, ?_⟩
  intro P hP
  obtain ⟨Q, hQ, hd⟩ := hnet P hP
  exact ⟨⟨Q, hQ⟩, hd⟩

variable [IsFiniteMeasure μ]

theorem finite_tube_laws_of_common_truncations [BorelSpace V] (hK : IsCompact K)
    (hX : IsCompact X) (hη : 0 < η) (hL : 0 < L) (hq : 0 ≤ q)
    (h : ∀ P ∈ K, RootTubeTruncation μ X P η q v C L) :
    FiniteTubeLaws μ K X (η / 2) q v C L :=
  finite_tube_laws_of_common hK hη fun P hp => tube_limit_root hX hL hq (h P hp)

/-- If the neighbourhood and the two constants are initially local,
compactness supplies positive uniform slack and finite constants. -/
theorem common_tube_laws (hK : IsCompact K) (hq : 0 ≤ q)
    (h : ∀ P ∈ K, ∃ η > 0, ∃ C > 0, ∃ L > 0, RootTubeLaw μ X P η q v C L) :
    ∃ η > 0, ∃ C ≥ 1, ∃ L ≥ 1, ∀ P ∈ K, RootTubeLaw μ X P η q v C L := by
  refine hK.induction_on (p := fun S => ∃ η > 0, ∃ C ≥ 1, ∃ L ≥ 1,
    ∀ P ∈ S, RootTubeLaw μ X P η q v C L) ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, 1, le_rfl, 1, le_rfl, fun _ hp => False.elim hp⟩
  · rintro S S' hS ⟨a, ha, c, hc, l, hl, hu⟩
    exact ⟨a, ha, c, hc, l, hl, fun P hp => hu P (hS hp)⟩
  · rintro S S' ⟨a, ha, c, hc, l, hl, hu⟩ ⟨b, hb, d, _, m, _, hw⟩
    have hcd : 1 ≤ max c d := hc.trans (le_max_left _ _)
    refine ⟨min a b, lt_min ha hb, max c d, hcd, max l m, hl.trans (le_max_left _ _), ?_⟩
    intro P hp
    rcases hp with hp | hp
    · exact (hu P hp).relax hq (by simp) (le_max_left _ _)
        (zero_le_one.trans hcd) (le_max_left _ _)
    · exact (hw P hp).relax hq (by simp) (le_max_right _ _)
        (zero_le_one.trans hcd) (le_max_right _ _)
  · intro P hp
    obtain ⟨a, ha, c, hc, l, _, hu⟩ := h P hp
    refine ⟨Metric.ball P (a / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds P (half_pos ha)), a / 2, half_pos ha,
      max c 1, le_max_right _ _, max l 1, le_max_right _ _, ?_⟩
    intro Q hQ
    exact hu.relax hq ((add_le_add le_rfl (Metric.mem_ball.mp hQ).le).trans_eq
      (add_halves a)) (le_max_left _ _) (hc.le.trans (le_max_left _ _)) (le_max_left _ _)

theorem finite_tube_laws (hK : IsCompact K) (hq : 0 ≤ q)
    (h : ∀ P ∈ K, ∃ η > 0, ∃ C > 0, ∃ L > 0, RootTubeLaw μ X P η q v C L) :
    ∃ δ > 0, ∃ C ≥ 1, ∃ L ≥ 1, FiniteTubeLaws μ K X δ q v C L := by
  obtain ⟨η, hη, C, hC, L, hL, hu⟩ := common_tube_laws hK hq h
  exact ⟨η / 2, half_pos hη, C, hC, L, hL, finite_tube_laws_of_common hK hη hu⟩

theorem finite_tube_laws_of_truncations [BorelSpace V] (hK : IsCompact K) (hX : IsCompact X)
    (hq : 0 ≤ q)
    (h : ∀ P ∈ K, ∃ η > 0, ∃ C > 0, ∃ L > 0, RootTubeTruncation μ X P η q v C L) :
    ∃ δ > 0, ∃ C ≥ 1, ∃ L ≥ 1, FiniteTubeLaws μ K X δ q v C L := by
  apply finite_tube_laws hK hq
  intro P hp
  obtain ⟨a, ha, c, hc, l, hl, hu⟩ := h P hp
  exact ⟨a, ha, c, hc, l, hl, tube_limit_root hX hl hq hu⟩

end JointCap
