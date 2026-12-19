import JointCap.GridProbabilityLimit
import JointCap.Space

/-! Passing simultaneous tube bounds to one probability without
requiring any regularity of the observations outside the carrier. -/

noncomputable section

open MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [MetricSpace V] [NormedAddCommGroup Y]
  {X : Set V} {F : V → Y}

def OpenTube (X : Set V) (F : V → Y) (y : Y) (r : ℝ) :=
  X ∩ F ⁻¹' Metric.ball y r

theorem openTube_relative (hX : IsCompact X) (hF : ContinuousOn F X) (y : Y) (r : ℝ) :
    ∃ U : Set V, IsOpen U ∧ X ∩ U = OpenTube X F y r := by
  let U := (X ∩ F ⁻¹' (Metric.ball y r)ᶜ)ᶜ
  refine ⟨U, (hF.preimage_isClosed_of_isClosed hX.isClosed
    Metric.isOpen_ball.isClosed_compl).isOpen_compl, ?_⟩
  ext x
  by_cases hx : x ∈ X <;> simp [U, OpenTube, hx]

variable [MeasurableSpace V] [BorelSpace V]

/-- A weak cluster point works for every continuous-on-carrier
observation, with each tube allowed its own eventual threshold. -/
theorem tube_limit_filter {ι : Type*} {l : Filter ι} [l.NeBot]
    (hX : IsCompact X) (m : ι → Measure V)
    (hp : ∀ n, IsProbabilityMeasure (m n)) (hs : ∀ n, ∀ᵐ x ∂m n, x ∈ X) :
    ∃ ν : Measure V, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ X) ∧
      ∀ F : V → Y, ContinuousOn F X → ∀ (y : Y) (r M : ℝ),
        (∀ᶠ n in l, (m n).real (Tube X F y r) ≤ M) →
        ν.real (OpenTube X F y r) ≤ M := by
  obtain ⟨ν, _, hν, hu⟩ := compact_probability_cluster (L := l) hX m hp hs
  refine ⟨ν, inferInstance, hν, ?_⟩
  intro F hF y r M hb
  obtain ⟨U, ho, he⟩ := openTube_relative hX hF y r
  rw [← he]
  refine (measureReal_mono (μ := (ν : Measure V))
    (show X ∩ U ⊆ U from Set.inter_subset_right)).trans (hu U ho M ?_)
  filter_upwards [hb] with n hn
  haveI : IsProbabilityMeasure (m n) := hp n
  have he' : (m n).real U = (m n).real (X ∩ U) := by
    apply measureReal_congr
    filter_upwards [hs n] with x hx
    exact propext (and_iff_right hx).symm
  rw [he', he]
  have hsub : OpenTube X F y r ⊆ Tube X F y r :=
    fun _ hx => ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩
  exact (measureReal_mono (μ := m n) hsub).trans hn

theorem tube_limit (hX : IsCompact X) (m : ℕ → Measure V)
    (hp : ∀ n, IsProbabilityMeasure (m n)) (hs : ∀ n, ∀ᵐ x ∂m n, x ∈ X) :
    ∃ ν : Measure V, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ X) ∧
      ∀ F : V → Y, ContinuousOn F X → ∀ (y : Y) (r M : ℝ),
        (∀ᶠ n in atTop, (m n).real (Tube X F y r) ≤ M) →
        ν.real (OpenTube X F y r) ≤ M :=
  tube_limit_filter (Y := Y) (l := atTop) hX m hp hs

end JointCap
