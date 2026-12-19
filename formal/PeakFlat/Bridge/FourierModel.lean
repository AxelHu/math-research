import PeakFlat.Bridge.OrbitSpan
import PeakFlat.ActualSpectrumPackingLower
import PeakFlat.FourierStrict
import PeakFlat.ClockCommonPeakHeight

/-! The genuine Fourier transform satisfies precisely the hypotheses
of the two-peak argument. A single extremizing sequence then selects
a projection preserving its actual height. -/

noncomputable section
namespace PeakBridge
open MeasureTheory Filter Topology Finset Metric
open PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate PeakFlat.LowPassSchwartz
  PeakFlat.ScaledSimilarityClosure PeakFlat.FourierStrict PeakFlat.ClockCommonPeakHeight
  PeakFlat.ActualSpectrumPackingLower PeakFlat.PeakProjectionMeasure PeakFlat.PeakProjectionSystem
open scoped ENNReal NNReal Pointwise

variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [Nontrivial V] in
theorem fourier_model (ν : Measure V) [IsProbabilityMeasure ν] (hθ : 0 < peakHeight ν)
    (A : I → V →L[ℝ] V) (b : I → V) (p : I → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => A i x+b i))
    (r : I → ℝ) (hR : ∀ i, adjointRatio (A i) (r i))
    {a β : ℝ} (ha : 0<a) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ i, a≤r i) (hHi : ∀ i, r i≤β)
    (Q : ℝ≥0) (hSupp : ∀ x∈ν.support, ‖x‖≤(Q:ℝ)) (hSpan : affineSpan ℝ ν.support=⊤) :
    ∃ T : PeakSystem I V, T.F=fourier ν ∧ T.θ=peakHeight ν ∧ ∀ i, (A i).adjoint = T.L i := by
  have hS : Submodule.span ℝ ((fun z : V×V => z.1-z.2) '' (ν.support×ˢν.support))=⊤ := by
    have e : (fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support)=ν.support-ᵥν.support := by
      ext z
      constructor
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        exact ⟨x,hx,y,hy,rfl⟩
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    rw [e,← vectorSpan_def ℝ]
    exact AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V V hSpan
  have hgap := (strict_norm_all_and_gap univ p A b ν (fun i _ => (hp i).le) hm hν
    hS Q.2 hSupp ha hβ hβ₁
    (fun i _ x => by rw [hR i x]; exact mul_le_mul_of_nonneg_right (hLo i) (norm_nonneg x))
    (fun i _ x => by rw [hR i x]; exact mul_le_mul_of_nonneg_right (hHi i) (norm_nonneg x))).2
  obtain ⟨M,hM⟩ := fourier_lipschitz_of_bounded ν Q
    ((show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp)
  refine ⟨{
      F := fourier ν
      p := p
      L := fun i => (A i).adjoint
      c := fun i x => phase x (b i)
      r := r
      a := a
      β := β
      θ := peakHeight ν
      p_pos := hp
      mass := hm
      a_pos := ha
      β_lt := hβ₁
      lower := hLo
      upper := hHi
      ratio := hR
      char_add := fun i x y => phase_add x y (b i)
      char_unit := fun i x => phase_norm x (b i)
      bounded := fourier_norm_le_one ν
      normalized := by simp [PeakFlat.ActualFourierLaw.fourier]
      regular := ⟨M,M.2,fun x y => by simpa only [dist_eq_norm] using hM.dist_le_mul x y⟩
      eqn := fun x => by
        simpa only [mul_assoc] using
          (fourier_similarity_equation univ p A b ν (fun i _ => (hp i).le) hν x).symm
      θ_pos := hθ
      tail := ?_
      gap := hgap
    },rfl,rfl,fun _ => rfl⟩
  intro ε hε
  have h := norm_fourier_eventually_lt_peak ν (lt_add_of_pos_right (peakHeight ν) hε)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨R,fun x hx => (hR _ hx x rfl).le⟩

omit [Nontrivial V] [MeasurableSpace V] [BorelSpace V] in
theorem normalized_subsequence (x : ℕ → V) (hx : Tendsto (fun n => ‖x n‖) atTop atTop) :
    ∃ (u : V) (f : ℕ → ℕ), ‖u‖=1 ∧ StrictMono f ∧
      Tendsto (fun n => ‖x (f n)‖⁻¹ • x (f n)) atTop (𝓝 u) := by
  let y (n : ℕ) := ‖x n‖⁻¹ • x n
  have hn (n : ℕ) (hn : 0 < ‖x n‖) : ‖y n‖=1 := by
    rw [show y n = ‖x n‖⁻¹ • x n from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne']
  have hball (n : ℕ) : y n ∈ closedBall (0:V) 1 := by
    rw [mem_closedBall,dist_zero_right]
    by_cases he : x n=0
    · simp [y,he]
    · exact (hn n (norm_pos_iff.mpr he)).le
  obtain ⟨u,_,f,hf,hu⟩ := (isCompact_closedBall (0:V) 1).tendsto_subseq hball
  refine ⟨u,f,tendsto_nhds_unique hu.norm ?_,hf,hu⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(hx.comp hf.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n h
  exact (hn (f n) h).symm

omit [Nontrivial V] [MeasurableSpace V] [BorelSpace V] in
theorem transverse_error (W : Submodule ℝ V) {u : V} (hu : u ∈ W) {x : ℕ → V}
    (hx : Tendsto (fun n => ‖x n‖⁻¹ • x n) atTop (𝓝 u)) :
    Tendsto (fun n => ‖x n-W.starProjection (x n)‖/‖x n‖) atTop (𝓝 0) := by
  have h := (hx.sub ((W.starProjection.continuous.tendsto u).comp hx)).norm
  rw [Submodule.starProjection_eq_self_iff.mpr hu,sub_self,norm_zero] at h
  apply h.congr
  intro n
  simp only [Function.comp_apply,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _)),div_eq_mul_inv,mul_comm]

end PeakBridge
