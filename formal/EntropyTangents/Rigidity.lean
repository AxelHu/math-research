import EntropyTangents.Labels
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
The limiting parameter u belongs to (0, 1]. Its measure need only be
finite away from zero. The truncated label price prevents infinite mass
at the open end and forces the whole measure to be a point mass.
-/

noncomputable section

namespace EntropyTangents

open MeasureTheory Filter Topology

theorem truncated_moment {μ : Measure ℝ} (hpos : ∀ᵐ u ∂μ, 0 < u)
    (hi : Integrable (fun u => u) μ) (hfirst : ∫ u, u ∂μ = 1)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hzero : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, max (u - 2 * ε n) 0 ∂μ) atTop (𝓝 1) := by
  rw [← hfirst]
  refine tendsto_integral_of_dominated_convergence (fun u => u) ?_ hi ?_ ?_
  · intro n
    exact (continuous_id.sub continuous_const |>.max continuous_const).aestronglyMeasurable
  · intro n
    filter_upwards [hpos] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self u (mul_nonneg (by norm_num) (hε n))) hu.le
  · filter_upwards [hpos] with u hu
    convert ((tendsto_const_nhds (x := u)).sub
      (hzero.const_mul 2)).max (tendsto_const_nhds (x := (0:ℝ))) using 2
    simp [hu.le]

theorem bounded_mass {μ : Measure ℝ} (hpos : ∀ᵐ u ∂μ, 0 < u)
    (hsmall : ∀ η > (0:ℝ), μ (Set.Ioi η) ≤ 1) : μ Set.univ ≤ 1 := by
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hzero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmono : Monotone (fun n => Set.Ioi (ε n)) := by
    intro n m h
    exact Set.Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) 1))
  calc
    μ Set.univ ≤ μ (⋃ n, Set.Ioi (ε n)) := by
      apply measure_mono_ae
      filter_upwards [hpos] with u hu
      intro _
      obtain ⟨n, hn⟩ := (hzero.eventually (gt_mem_nhds hu)).exists
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    _ ≤ 1 := by
      rw [hmono.measure_iUnion]
      exact iSup_le fun n => hsmall _ (by unfold ε; positivity)

theorem single_atom {μ : Measure ℝ} (hmass : μ Set.univ ≤ 1)
    (hupp : ∀ᵐ u ∂μ, u ≤ 1) (hi : Integrable (fun u => u) μ)
    (hfirst : ∫ u, u ∂μ = 1) : μ = Measure.dirac 1 := by
  letI : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have heq : (∫ _u, (1 : ℝ) ∂μ) = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [integral_const, measureReal_def] using
        (ENNReal.toReal_mono ENNReal.one_ne_top hmass)
    · exact hfirst.ge.trans (integral_mono_ae hi (integrable_const (1:ℝ)) hupp)
  have htotal : μ Set.univ = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    simpa [integral_const, measureReal_def] using heq
  have hzero : ∫ u, (1 - u) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hi, heq, hfirst, sub_self]
  have ha : (fun u => (1:ℝ) - u) =ᶠ[ae μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (hupp.mono fun _ hu => sub_nonneg.mpr hu) ((integrable_const 1).sub hi)).mp hzero
  have hid : id =ᶠ[ae μ] (fun _ => (1:ℝ)) := by
    filter_upwards [ha] with u h
    exact (sub_eq_zero.mp h).symm
  calc
    μ = μ.map id := Measure.map_id.symm
    _ = μ.map (fun _ => (1:ℝ)) := Measure.map_congr hid
    _ = Measure.dirac 1 := by rw [Measure.map_const, htotal, one_smul]

/-- The second price can be zero. A nontrivial coprime part is essential. -/
theorem rare_rigidity {p₀ p₁ : ℕ} (hp₀ : 1 < p₀) (hp₁ : 0 < p₁)
    {μ : Measure ℝ} (hs : ∀ᵐ u ∂μ, 0 < u ∧ u ≤ 1)
    (hi : Integrable (fun u => u) μ) (hfirst : ∫ u, u ∂μ = 1)
    (hfin : ∀ η > (0:ℝ), μ (Set.Ioi η) < ⊤)
    (hprice : ∀ η : ℝ, 0 < η → η < 1/4 →
      μ.real (Set.Ioi η) * Real.log p₀ +
        (∫ u, max (u - 2 * η) 0 ∂μ) * Real.log p₁ ≤ Real.log ((p₀:ℝ) * p₁)) :
    μ = Measure.dirac 1 := by
  have hpos : ∀ᵐ u ∂μ, 0 < u := hs.mono fun _ h => h.1
  refine single_atom (bounded_mass hpos ?_) (hs.mono fun _ h => h.2) hi hfirst
  intro η hη
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε : ∀ n, 0 < ε n := by intro n; unfold ε; positivity
  have hzero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : 1 < (p₀:ℝ) := by exact_mod_cast hp₀
  have hq : 0 < (p₁:ℝ) := by exact_mod_cast hp₁
  have hl := (truncated_moment hpos hi hfirst (fun n => (hε n).le) hzero).mul_const
    (Real.log p₁)
  have hlim := (tendsto_const_nhds (x := μ.real (Set.Ioi η) * Real.log p₀)).add hl
  have hbound : μ.real (Set.Ioi η) * Real.log p₀ + 1 * Real.log p₁ ≤
      Real.log ((p₀:ℝ) * p₁) := by
    apply le_of_tendsto hlim
    filter_upwards [hzero.eventually (gt_mem_nhds hη),
      hzero.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n hn hsmall
    have hm : μ.real (Set.Ioi η) ≤ μ.real (Set.Ioi (ε n)) :=
      ENNReal.toReal_mono (hfin _ (hε n)).ne (measure_mono (Set.Ioi_subset_Ioi hn.le))
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hm (Real.log_pos hp).le) _).trans
      (hprice _ (hε n) hsmall)
  rw [Real.log_mul (by linarith) hq.ne'] at hbound
  have hmass : μ.real (Set.Ioi η) ≤ 1 :=
    (mul_le_mul_iff_left₀ (Real.log_pos hp)).mp (by linarith)
  apply (ENNReal.toReal_le_toReal (hfin η hη).ne ENNReal.one_ne_top).mp
  simpa [measureReal_def] using hmass

end EntropyTangents
