import TerminalDensity.Triad
import TerminalDensity.LocalAdd.Certificate

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

variable {A B m : ℝ → ℝ}

theorem Approximation.triad (p : Approximation A B m)
    (ha : Profile A) (hb : Profile B) (hm : Profile m)
    (hs : ∀ᵐ y : ℝ, 1 ≤ y → m y = 0) : Triad A B m := by
  constructor
  · exact ha
  · exact hb
  · exact hm
  let H := {z : ℝ × ℝ | 0 < z.1 → z.1 < z.2 → 0 < A z.1 → 0 < m z.2 →
    min 1 (A z.1 + m z.2) ≤ B (2*z.2-z.1)}
  have hmeas : MeasurableSet H := by
    unfold H
    apply (measurableSet_lt measurable_const measurable_fst).imp
    apply (measurableSet_lt measurable_fst measurable_snd).imp
    apply (measurableSet_lt measurable_const (ha.meas.comp measurable_fst)).imp
    apply (measurableSet_lt measurable_const (hm.meas.comp measurable_snd)).imp
    exact measurableSet_le (measurable_const.min
      ((ha.meas.comp measurable_fst).add (hm.meas.comp measurable_snd)))
      (hb.meas.comp ((measurable_const.mul measurable_snd).sub measurable_fst))
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  filter_upwards [ha.deriv zero_le_two] with x hx
  have hB := hb.deriv zero_le_two
  have ht := (quasiMeasurePreserving_add_right volume (-x)).ae hB
  have hB' := scale_ae ht (show (2 : ℝ) ≠ 0 by norm_num)
  filter_upwards [hm.deriv zero_le_two,hs,hB'] with y hy hmy hdy
  intro h₁ h₂ h₃ h₄
  have htop : y < 1 := lt_of_not_ge fun h => h₄.ne' (hmy h)
  simp only [← sub_eq_add_neg] at hdy
  exact p.limit_at ha hb hm h₁ h₂ htop
    (hx ⟨h₁.le, by linarith⟩) (hdy ⟨by linarith, by linarith⟩)
    (hy ⟨by linarith, by linarith⟩) h₃ h₄

/-- An outer limit removes the incoming rank threshold.
No common choice of representatives of exceptional sets is required. -/
theorem threshold_triad {f : ℕ → ℝ → ℝ} (p : ∀ i, Approximation (f i) B m)
    (hf : ∀ i, Profile (f i)) (ha : Profile A) (hb : Profile B) (hm : Profile m)
    (hs : ∀ᵐ y : ℝ, 1 ≤ y → m y = 0)
    (he : ∀ᵐ x : ℝ, Tendsto (fun i => f i x) atTop (𝓝 (A x))) :
    Triad A B m := by
  refine ⟨ha,hb,hm,?_⟩
  have ha' : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
      Tendsto (fun i => f i z.1) atTop (𝓝 (A z.1)) :=
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae he
  have hs' := ae_all_iff.mpr fun i => ((p i).triad (hf i) hb hm hs).add
  filter_upwards [ha',hs'] with z hz hz'
  intro h₁ h₂ h₃ h₄
  have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.min
    (hz.add (tendsto_const_nhds (x := m z.2)))
  apply le_of_tendsto ht
  filter_upwards [hz.eventually (lt_mem_nhds h₃)] with i hi
  exact hz' i h₁ h₂ hi h₄

end TerminalDensity.LocalAdd
