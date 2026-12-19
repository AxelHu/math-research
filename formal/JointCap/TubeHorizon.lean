import JointCap.TubeTerminal
import JointCap.TubeStep
import JointCap.GridTubeCover

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical
variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C L : ℝ}

variable [BorelSpace V] [IsProbabilityMeasure μ] {D : ℝ}

/-- At every horizon there is a single auxiliary probability for all
the tubes of the root, even if they use different perturbations. -/
theorem finite_horizon
    (hb : ∀ P ∈ K, SurplusBlock μ K X P η T q v)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hη : 0 ≤ η) (hq : 0 ≤ q) (hq' : q < 1) (hv : 0 ≤ v)
    (hD : 0 ≤ D) (hbound : ∀ P ∈ K, ∀ F : V → Y, Near X P F η →
      ∀ x ∈ X, ∀ z ∈ X, dist (F x) (F z) ≤ D)
    (n : ℕ) (P : V →L[ℝ] Y) (hP : P ∈ K) :
    ∃ m : Measure V, IsProbabilityMeasure m ∧ (∀ᵐ x ∂m, x ∈ X) ∧
      TubeUntil μ m X P η q v (exp (T * ((1 - q) * v))) (1 + D * exp T) (T + n) := by
  induction n generalizing P with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    refine ⟨μ, inferInstance, hμ, ?_⟩
    intro F hf y t ht
    exact terminal_tube hμ (hbound P hP F hf) hD hq' hv ht y
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    obtain ⟨_, B, hB⟩ := hb P hP
    choose m hp hs hn using fun i : B.family.I =>
      ih _ (B.valid.stable i P hP)
    have hprob := B.mixture_prob hB m hp
    refine ⟨B.mixture m, hprob, B.mixture_carrier hX.measurableSet m hs, ?_⟩
    intro F hf y t ht
    rcases le_total t T with h | h
    · exact terminal_tube hμ (hbound P hP F hf) hD hq' hv h y
    · exact B.tube_step hB hX hμ hη hq hq' (exp_pos _).le m hp hs hn hf y h ht

/-- The same exponent and comparison constants survive passage to a
weak limit. Each root uses one measure on its entire neighborhood. -/
theorem SmallLocalCharges.tube_laws (h : SmallLocalCharges μ K X q v)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hK : IsCompact K) (hne : K.Nonempty)
    (hq : 0 ≤ q) (hq' : q < 1) (hv : 0 ≤ v) :
    ∃ δ > 0, ∃ C ≥ 1, ∃ L ≥ 1, FiniteTubeLaws μ K X δ q v C L := by
  obtain ⟨ε, hε, U, hh⟩ := h.blocks hK
  obtain ⟨M, hM, hm⟩ := bounded_readings hX hK hne hε.le
  let T := max 0 U
  have hT : 0 ≤ T := le_max_left _ _
  have hblocks (Q) (hQ : Q ∈ K) : SurplusBlock μ K X Q ε T q v :=
    (hh Q hQ).relax (by simp) (le_max_right _ _)
  have hc := Real.one_le_exp_iff.mpr
    (mul_nonneg hT (mul_nonneg (sub_nonneg.mpr hq'.le) hv))
  have hl : 1 ≤ 1 + M * exp T := le_add_of_nonneg_right (mul_nonneg hM (exp_pos _).le)
  refine ⟨ε / 2, half_pos hε, _, hc, _, hl,
    finite_tube_laws_of_common_truncations hK hX hε (zero_lt_one.trans_le hl) hq ?_⟩
  intro Q hQ n
  obtain ⟨m, hp, hs, hn⟩ := finite_horizon hblocks hX hμ hε.le hq hq' hv hM hm n Q hQ
  refine ⟨m, hp, hs, ?_⟩
  intro F hf y t ht
  exact hn F hf y t (ht.trans (le_add_of_nonneg_left hT))

end JointCap
