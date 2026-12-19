import JointCap.PeakGaps

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

variable {C : ℝ}

theorem Strong.single (h : Strong μ K X η q v C) (A : Assignment X K η) :
    normalizedMoment q v A.part.time (μ.real A.part.piece) ≤ C := by
  have hd : Set.PairwiseDisjoint (↑({()} : Finset Unit) : Set Unit) (fun _ => A.part.piece) := by
    intro i _ j _ hij
    exact False.elim (hij (Subsingleton.elim i j))
  simpa only [Finset.sum_singleton, Assignment.moment, Part.moment] using
    h Unit {()} (fun _ => A) hd

theorem normalizedMoment_single {t m : ℝ} (hm : 0 ≤ m) (hq : 0 < q)
    (h : normalizedMoment q v t m ≤ C) :
    m ≤ exp (log C / q) * exp (-((q - 1) * v / q) * t) := by
  rcases hm.eq_or_lt with he | he
  · rw [← he]
    exact (mul_pos (exp_pos _) (exp_pos _)).le
  rw [normalizedMoment, rpow_def_of_pos he, ← exp_add] at h
  have hl := Real.log_le_log (exp_pos _) h
  rw [Real.log_exp] at hl
  rw [← exp_add, ← Real.log_le_iff_le_exp he]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ ≤ log C - (q - 1) * (v * t) := by linarith only [hl]
    _ = _ := by field_simp; ring

variable [BorelSpace V]

theorem Strong.tube (h : Strong μ K X η q v C) (hX : IsCompact X) (hq : 0 < q)
    {P : V →L[ℝ] Y} (hP : P ∈ K) {F : V → Y} (hF : Near X P F η)
    (y : Y) (r : ℝ) (hr : 0 < r) :
    μ.real (Tube X F y r) ≤ exp (log C / q) * r ^ ((q - 1) * v / q) := by
  let A : Assignment X K η := ⟨P, hP, Tube X F y r, F, y, -log r,
    (hF.compact_tube hX y r).measurableSet, hF, by rw [neg_neg, exp_log hr]⟩
  have hm := normalizedMoment_single measureReal_nonneg hq (h.single A)
  change μ.real (Tube X F y r) ≤ exp (log C / q) * exp (-((q - 1) * v / q) * -log r) at hm
  rw [neg_mul_neg, mul_comm _ (log r), ← rpow_def_of_pos hr] at hm
  exact hm

theorem large_order {w : ℝ} (hv : 0 ≤ v) (hw : v < w) :
    ∃ q > 1, v < (q - 1) * w / q := by
  let q := (w + 1) / (w - v)
  have hq : 1 < q := (lt_div_iff₀ (sub_pos.mpr hw)).mpr (by linarith)
  have he : q * (w - v) = w + 1 := div_mul_cancel₀ _ (sub_pos.mpr hw).ne'
  exact ⟨q, hq, (lt_div_iff₀ (zero_lt_one.trans hq)).mpr (by linarith only [he])⟩

variable [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsProbabilityMeasure μ] {a : Family V}

/-- At the infinite order the original probability itself works. The finite
order is chosen only after fixing a common surplus over the threshold. -/
theorem peak_one_measure (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hv : 0 ≤ v) (hd : ∀ P ∈ K, (v : EReal) < gridUpperMinDimension μ P) :
    ∃ w > v, ∃ δ > 0, ∃ C > 0, ∀ P ∈ K, ∀ (F : V → Y) (y : Y) (r : ℝ), 0 < r →
      Near X P F δ → μ.real (Tube X F y r) ≤ C * r ^ w := by
  obtain ⟨_, _, w, _, hb, hH₀, hH, hw, hg⟩ := peak_gaps_gain ha hp ht hK hne hX hμ hd
  obtain ⟨s, hs, hs'⟩ := large_order hv hw
  obtain ⟨δ, hδ, D, _, hd'⟩ :=
    grid_strong ha hp hx hX.measurableSet hμ hb hH₀ hH hK hs (hv.trans hw.le) (hg s hs)
  exact ⟨_, hs', δ, hδ, _, exp_pos _, fun _ hP _ y r hr hF =>
    hd'.tube hX (zero_lt_one.trans hs) hP hF y r hr⟩
end JointCap
