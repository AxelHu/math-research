import JointCap.PeakMeasure
import JointCap.GridMinimum

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

namespace FiniteHistogram

variable {B : Type*} {m : B → ℝ}

theorem peak (h : FiniteHistogram m) :
    ∃ z, 0 < m z ∧ (∀ w, m w ≤ m z) ∧ lawMinEntropy m = -log (m z) := by
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (occupiedLabels m) m
    (Finset.nonempty_of_sum_ne_zero (h.total.trans_ne one_ne_zero))
  have hp := (h.mem z).mp hz
  have hu (w : B) : m w ≤ m z := by
    by_cases hw : 0 < m w
    · exact hmax _ ((h.mem _).mpr hw)
    · exact (not_lt.mp hw).trans hp.le
  have hm : IsGreatest (Set.range m) (m z) := by
    refine ⟨⟨z, rfl⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hu w
  exact ⟨z, hp, hu, by rw [lawMinEntropy, hm.csSup_eq]⟩

theorem min_bounds (h : FiniteHistogram m) :
    0 ≤ lawMinEntropy m ∧ lawMinEntropy m ≤ log (occupiedLabels m).card := by
  obtain ⟨z, hp, hu, hmax⟩ := h.peak
  have hb : 1 ≤ ((occupiedLabels m).card : ℝ) * m z := by
    have hs := Finset.sum_le_sum (s := occupiedLabels m) fun i _ => hu i
    rwa [h.total, Finset.sum_const, nsmul_eq_mul] at hs
  have hl := log_le_log zero_lt_one hb
  rw [log_one, log_mul h.card_pos.ne' hp.ne'] at hl
  rw [hmax]
  exact ⟨neg_nonneg.mpr (log_nonpos hp.le (h.le_one z)), by linarith only [hl]⟩

theorem min_of_renyi (h : FiniteHistogram m) {q : ℝ} (hq : 1 < q) :
    (q-1) / q * lawRenyi m q ≤ lawMinEntropy m := by
  obtain ⟨z, hp, _, he⟩ := h.peak
  have hs : m z ^ q ≤ ∑ i ∈ occupiedLabels m, m i ^ q :=
    Finset.single_le_sum (f := fun i => m i ^ q)
      (fun i _ => Real.rpow_nonneg (h.nonneg i) q) ((h.mem z).mpr hp)
  have hl := log_le_log (Real.rpow_pos_of_pos hp q) hs
  rw [Real.rpow_def_of_pos hp, log_exp] at hl
  rw [lawRenyi, if_neg hq.ne', he]
  have hq' := zero_lt_one.trans hq
  calc
    _ = -(log (∑ i ∈ occupiedLabels m, m i ^ q)) / q := by
      rw [← neg_sub q 1, div_neg, mul_neg, div_mul_div_comm]
      rw [mul_comm q (q-1), mul_div_mul_left _ _ (sub_pos.mpr hq).ne', neg_div]
    _ ≤ _ := (div_le_iff₀ hq').mpr (by rw [neg_mul]; exact neg_le_neg hl)

end FiniteHistogram

variable [FiniteDimensional ℝ Y] [MeasurableSpace V] [MeasurableSpace Y]
  {μ : Measure V} {K : Set (V →L[ℝ] Y)} {P : V →L[ℝ] Y}
  {X : Set V} {F : V → Y} {q v C δ : ℝ} {a : Family V}

def imageMinEntropy (μ : Measure V) (F : V → Y) (n : ℝ) : ℝ :=
  lawMinEntropy (cellProbability (μ.map F) (imageGrid Y n))

def gridLowerMinDimension (μ : Measure V) (F : V → Y) : EReal :=
  liminf (fun n : ℝ => ((imageMinEntropy μ F n / n : ℝ) : EReal)) atTop

theorem gridLowerMin_le_upper (μ : Measure V) (P : V →L[ℝ] Y) :
    gridLowerMinDimension μ P ≤ gridUpperMinDimension μ P := by
  change liminf (fun n : ℝ => ((projectedMinEntropy μ P n / n : ℝ) : EReal)) atTop ≤ _
  exact liminf_le_limsup

variable [BorelSpace V] [BorelSpace Y] [IsProbabilityMeasure μ]

theorem peak_min_upper (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (P : V →L[ℝ] Y) :
    gridUpperMinDimension μ P ≤ ((Module.finrank ℝ Y : ℝ) : EReal) := by
  obtain ⟨C, hb⟩ := imageGrid_log_card_bound hX hμ P.continuous.continuousOn
  apply limsup_of_linear_ceiling (f := projectedMinEntropy μ P) C
  intro n hn
  exact (image_histogram hX hμ P.continuous.continuousOn n).min_bounds.2.trans (hb n hn)

theorem Strong.peak_entropy (h : Strong μ K X δ q v C)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hP : P ∈ K) (hF : Near X P F δ)
    (hq : 1 < q) (n : ℝ) :
    (q-1)*v/q * n - log C / q ≤ imageMinEntropy μ F n := by
  have hi := h.grid_entropy hX hμ hP hF hq n
  have he := (image_histogram hX hμ hF.cont n).min_of_renyi hq
  apply le_trans _ he
  have hp := zero_lt_one.trans hq
  have hq' := sub_pos.mpr hq
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (div_pos hq' hp).le)
  exact le_of_eq (by field_simp)

theorem upper_min_entropy_floor (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hv : 0 ≤ v) (hd : ∀ P ∈ K, (v : EReal) < gridUpperMinDimension μ P) :
    ∃ w > v, ∃ δ > 0, ∃ C : ℝ, ∀ P ∈ K, ∀ F : V → Y, Near X P F δ →
      ∀ n : ℝ, w * n - C ≤ imageMinEntropy μ F n := by
  obtain ⟨_, _, w, _, hb, hH₀, hH, hw, hg⟩ := peak_gaps_gain ha hp ht hK hne hX hμ hd
  obtain ⟨s, hs, hs'⟩ := large_order hv hw
  obtain ⟨ε, hε, D, _, hstrong⟩ :=
    grid_strong ha hp hx hX.measurableSet hμ hb hH₀ hH hK hs (hv.trans hw.le) (hg s hs)
  exact ⟨_, hs', ε, hε, log D / s, fun _ hP _ hF =>
    hstrong.peak_entropy hX hμ hP hF hs⟩

theorem peak_minimum (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
      gridUpperMinDimension μ P = d ∧ gridLowerMinDimension μ P = d ∧
      (∀ Q ∈ K, (d : EReal) ≤ gridLowerMinDimension μ Q ∧
        (d : EReal) ≤ gridUpperMinDimension μ Q) ∧
      Tendsto (fun n : ℝ => projectedMinEntropy μ P n / n) atTop (𝓝 d) ∧
      Tendsto (fun n : ℝ => sInf ((fun Q => projectedMinEntropy μ Q n / n) '' K))
        atTop (𝓝 d) := by
  have hs : UniformSurplus K (fun P => projectedMinEntropy μ P) := by
    intro u hu hd
    obtain ⟨w, hw, η, hη, D, hb⟩ := upper_min_entropy_floor ha hp ht hx hK hne hX hμ hu hd
    refine ⟨w, hw, D, ?_⟩
    intro P hP n _
    have hf : Near X P P η := (near_linear X P).relax (by simpa using hη.le)
    exact hb P hP P hf n
  obtain ⟨d, hd, hd', P, hP, hu, hl, hmin, htP, htK⟩ :=
    minimum_of_uniform_surplus (fun Q => projectedMinEntropy μ Q) hne
      (fun Q _ n _ => (image_histogram hX hμ Q.continuous.continuousOn n).min_bounds.1)
      (fun Q _ => peak_min_upper hX hμ Q) hs
  refine ⟨d, hd, hd', P, hP, hu, hl, ?_, htP, htK⟩
  exact fun Q hQ => ⟨hmin Q hQ, (hmin Q hQ).trans (gridLowerMin_le_upper μ Q)⟩
end JointCap
