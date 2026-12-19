import JointCap.GridAttainment
import JointCap.GridScaleCharges
import JointCap.GridMinimum

/-! Both one-scale tests yield the minimum dimension. At a fixed scale
each infimum over observations is attained. The two minimizing
observations are allowed to differ and to depend on the scale. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {ι : Type*} {S : Set ι} {f : ι → ℝ → ℝ} {v d : ℝ}

def GridScaleFormula (S : Set ι) (H L d : ℝ) (b g : ℝ → ι → ℝ) : Prop :=
  OneScaleFormula (scaleValue S (clippedScore H L b)) d ∧
  OneScaleFormula (scaleValue S g) d ∧
  ∀ n ≥ (1 : ℝ), ScaleAttained S (clippedScore H L b) n ∧ ScaleAttained S g n

theorem le_limit_of_entropy_floor (hne : S.Nonempty)
    (ht : Tendsto (infEntropyRate S f) atTop (𝓝 d))
    (D : ℝ) (hf : ∀ i ∈ S, ∀ t : ℝ, 0 < t → v * t - D ≤ f i t) : v ≤ d := by
  have hl : Tendsto (fun t : ℝ => v - D / t) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).sub (entropyGap_rate D)
  apply le_of_tendsto_of_tendsto hl ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨i, hi, rfl⟩
  rw [le_div_iff₀ ht', sub_mul, div_mul_cancel₀ _ ht'.ne']
  exact hf i hi t ht'

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] {μ : Measure V}
  {K : Set (V →L[ℝ] Y)} {a : Family V} {b : ℝ → Family V}
  {X : Set V} {R H J C q : ℝ}

/-- At any finite order the remaining pressure input needs only the
linear observations, with no perturbation or uniform improvement. -/
theorem StoppedGrids.finite_formula (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hne : K.Nonempty)
    (hq : 0 ≤ q) (hd : 0 ≤ d)
    (ht : Tendsto (infEntropyRate K (fun P => projectedGridEntropy μ P q)) atTop (𝓝 d))
    (hf : ∀ n ≥ (1 : ℝ), ∀ v ≥ (0 : ℝ), StrictCharges (b n) K R n q v →
      ∃ D : ℝ, ∀ P ∈ K, ∀ t : ℝ, 0 < t → v * t - D ≤ projectedGridEntropy μ P q t) :
    GridScaleFormula K H (log J) d (stoppedEntropy b q) (rootScore b R q) := by
  have hu (n : ℝ) (hn : 1 ≤ n) (v : ℝ) (hv : 0 ≤ v) (hr : ∀ P ∈ K, v < rootScore b R q n P) :
      v ≤ d := by
    obtain ⟨D, he⟩ := hf n hn v hv (s.root_charges ha hp hn hr)
    exact le_limit_of_entropy_floor hne ht D he
  obtain ⟨hl, hg⟩ := (s.finite hp hq).formula hne hd ht hu
  exact ⟨hl, hg, fun n hn => ⟨(s.attained ha hp hne hn).1 q, rootScore_attained hne b R q n⟩⟩

variable [BorelSpace Y] [IsProbabilityMeasure μ]

theorem StoppedGrids.one_scale (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hR : ∀ x ∈ X, ‖x‖ ≤ R) (hK : IsCompact K) (hne : K.Nonempty)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 1 ≤ q) (hd : 0 ≤ d)
    (ht : Tendsto (infEntropyRate K (fun P => projectedGridEntropy μ P q)) atTop (𝓝 d)) :
    GridScaleFormula K H (log J) d (stoppedEntropy b q) (rootScore b R q) := by
  apply s.finite_formula ha hp hne (zero_le_one.trans hq) hd ht
  intro n hn v hv h
  obtain ⟨δ, hδ, D, he⟩ := s.charge_floor ha hp hx hX hμ hR hK hn hq hv h
  refine ⟨D, ?_⟩
  intro P hP t _
  have hf : Near X P P δ := (near_linear X P).relax (by simpa using hδ.le)
  exact he P hP P hf t

/-- The family of stopped centers, the mesh and the constants precede
the order quantifier. Each order has its own asymptotic minimizer. -/
theorem grid_one_scale (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ R H J C : ℝ, ∃ b : ℝ → Family V, 1 ≤ R ∧ (∀ x ∈ X, ‖x‖ ≤ R) ∧
      IsGreatest (Set.range a.duration) H ∧ 0 < J ∧ StoppedGrids a μ K R H J C b ∧
      ∀ q ≥ (1 : ℝ), ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
        gridUpperDimension μ P q = d ∧ gridLowerDimension μ P q = d ∧
        (∀ Q ∈ K, (d : EReal) ≤ gridLowerDimension μ Q q ∧
          (d : EReal) ≤ gridUpperDimension μ Q q) ∧
        GridScaleFormula K H (log J) d (stoppedEntropy b q) (rootScore b R q) := by
  obtain ⟨R, H, J, C, b, hR, hr, hH, hJ, s⟩ := stoppedGrids_exist ha hp ht hK hne hX hμ
  refine ⟨R, H, J, C, b, hR, hr, hH, hJ, s, ?_⟩
  intro q hq
  obtain ⟨d, hd, hd', P, hP, hu, hl, hm, _, htK⟩ :=
    grid_minimum ha hp ht hx hK hne hX hμ hq
  exact ⟨d, hd, hd', P, hP, hu, hl, hm, s.one_scale ha hp hx hr hK hne hX hμ hq hd htK⟩

end JointCap
