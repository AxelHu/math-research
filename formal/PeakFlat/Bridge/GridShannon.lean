import PeakFlat.Bridge.GridMoments

/-! The Shannon loss under a translation is at most log(2^d).
Use the mass of neighboring translated boxes as the positive test
on each source box. The comparison of the logarithms holds almost
everywhere, so boxes of zero mass never enter a logarithm estimate. -/

noncomputable section
namespace PeakBridge.Grid
open MeasureTheory Measure Filter Finset PeakFlat.EuclideanGrid PeakFlat.FourierGaugeTranslation
  PeakFlat.MeshMaxMass PeakFlat.ActualMeshRate PeakFlat.EntropyBarrier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem cell_test (ν : Measure V) [IsProbabilityMeasure ν] {R r : ℝ} (hr : 0<r)
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (f : Addr V → ℝ) :
    Integrable (fun x => f (idx r x)) ν ∧
    (∫ x, f (idx r x) ∂ν) = ∑ z∈occupied ν R r, ν.real (mesh r z)*f z := by
  let B := occupied ν R r
  let g (z : Addr V) := (mesh r z).indicator (fun _ => f z)
  have hi : ∀ z∈B, Integrable (g z) ν :=
    fun z _ => (integrable_const _).indicator (mesh_measurable r z)
  have he : (fun x => f (idx r x)) =ᵐ[ν] (fun x => ∑ z∈B, g z x) := by
    filter_upwards [occupied_cover ν hr hR] with x hx
    obtain ⟨z,hz,hx⟩ := hx
    rw [idx_eq_of_mesh hr hx,Finset.sum_eq_single_of_mem z hz]
    · exact (Set.indicator_of_mem hx (fun _ => f z)).symm
    · intro y _ hy
      exact Set.indicator_of_notMem (fun h => hy ((idx_eq_of_mesh hr h).symm.trans
        (idx_eq_of_mesh hr hx))) _
  refine ⟨(integrable_congr he).mpr (integrable_finset_sum B hi),?_⟩
  rw [integral_congr_ae he,integral_finset_sum _ hi]
  exact Finset.sum_congr rfl (fun z _ => integral_indicator_const (f z) (mesh_measurable r z))

theorem shannon_bound (ν : Measure V) [IsProbabilityMeasure ν] (c : V)
    {R S r : ℝ} (hr : 0<r) (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R)
    (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S) :
    meshEntropy ν R r - meshEntropy (translate ν c) S r ≤ Real.log (count V) := by
  let μ := translate ν c
  letI : IsProbabilityMeasure μ := translate_probability ν c
  let W (z : Addr V) := μ.real (mesh r z)
  let F (z : Addr V) := ∑ e : Carry V, W (shift r c e z)
  have hFp (z) (hz : z∈occupied ν R r) : 0 < F z :=
    (occupied_positive ν hz).trans_le (mass_le_neighbors ν c hr z)
  have hF : (∑ z∈occupied ν R r, F z) ≤ count V := by
    have H := shifted_sum μ hr hS c (occupied ν R r) id (fun _ hx => hx) rfl
    simpa only [id_eq,occupied_probability_sum μ hr hS,mul_one] using H
  have hFm : 0 < ∑ z∈occupied ν R r, F z := by
    apply Finset.sum_pos hFp
    by_contra he
    have h := occupied_probability_sum ν hr hR
    simp [Finset.not_nonempty_iff_eq_empty.mp he] at h
  have hbar := (finite_entropy_against_positive_test (occupied ν R r) (fun z => ν.real (mesh r z)) F
    (fun _ hz => occupied_positive ν hz) (occupied_probability_sum ν hr hR) hFp).trans
    (Real.log_le_log hFm hF)
  have hidx : ∀ᵐ x ∂ν, 0 < W (idx r (x+c)) := by
    have H : ∀ᵐ y ∂μ, 0 < W (idx r y) := by
      filter_upwards [occupied_cover μ hr hS] with y hy
      obtain ⟨z,hz,hy⟩ := hy
      rw [idx_eq_of_mesh hr hy]
      exact occupied_positive μ hz
    exact ae_of_ae_map (show Measurable (fun x : V => x+c) by fun_prop).aemeasurable H
  obtain ⟨hI,hvalue⟩ := cell_test ν hr hR (fun z => Real.log (F z))
  obtain ⟨hJ,hother⟩ := cell_test μ hr hS (fun z => Real.log (W z))
  let f := fun y => Real.log (W (idx r y))
  have hJ' : Integrable (fun x => f (x+c)) ν :=
    (MeasurableEquiv.addRight c).measurableEmbedding.integrable_map_iff.mp hJ
  have hle : (∫ x, f (x+c) ∂ν) ≤ ∫ x, Real.log (F (idx r x)) ∂ν := by
    apply integral_mono_ae hJ' hI
    filter_upwards [hidx] with x hx
    apply Real.log_le_log hx
    obtain ⟨e,he⟩ := shift_idx r x c
    rw [he]
    exact single_le_sum (f:=fun t => W (shift r c t (idx r x))) (fun _ _ => measureReal_nonneg)
      (mem_univ e)
  have hcomp : (∫ x, f (x+c) ∂ν) = ∫ y, f y ∂μ :=
    (integral_map_equiv (MeasurableEquiv.addRight c) f).symm
  rw [hcomp,hvalue,hother] at hle
  change entropy _ _ - -(∑ z∈occupied μ S r, μ.real (mesh r z)*Real.log (W z)) ≤ _
  rw [sub_neg_eq_add]
  exact (add_le_add_right hle _).trans hbar

theorem shannon_error (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {R S r : ℝ} (hr : 0<r)
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S) :
    |meshEntropy ν R r - meshEntropy (translate ν c) S r| ≤ Real.log (count V) := by
  letI := translate_probability ν c
  have hb := shannon_bound (translate ν c) (-c) hr hS (S:=R) (by rw [translate_cancel]; exact hR)
  rw [translate_cancel] at hb
  exact abs_sub_le_iff.mpr ⟨shannon_bound ν c hr hR hS,hb⟩

end PeakBridge.Grid
