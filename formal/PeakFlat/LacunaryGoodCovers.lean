import PeakFlat.GoodBadMeshCells
import PeakFlat.EventualFiniteCovers
import PeakFlat.FrequentPeaks

/-! Clock cutoffs give actual good cells at every sufficiently small
mesh. Their cardinality and the measure outside their union have
complementary power bounds with the same explicit loss. -/
noncomputable section
namespace PeakFlat.LacunaryGoodCovers
open MeasureTheory Measure Set Finset Real Module Metric Topology Filter
open PeakFlat.GoodBadMeshCells PeakFlat.EuclideanGrid PeakFlat.FrequentPeaks
  PeakFlat.ActualRieszCells PeakFlat.PhaseTestTail PeakFlat.EventualFiniteCovers
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem good_cover_complement_mass (ν : Measure V) [IsProbabilityMeasure ν]
    {R r : ℝ} (hr : 0<r) (hB : ∀ᵐ x ∂ν,‖x‖≤R) {n : ℕ} (Y : Fin n→V→ℝ) (b : ℝ) :
    ν.real (finiteCover (goodCells ν R r Y b) (mesh r))ᶜ =
      ∑ z∈badCells ν R r Y b,ν.real (mesh r z) := by
  classical
  let G := goodCells ν R r Y b
  let B := badCells ν R r Y b
  have hG : G⊆occupied ν R r := Finset.filter_subset _ _
  have hA : (finiteCover G (mesh r))ᶜ=ᵐ[ν] finiteCover B (mesh r) := by
    filter_upwards [occupied_cover ν hr hB] with x hx
    apply propext
    change x∉finiteCover G (mesh r) ↔ x∈finiteCover B (mesh r)
    constructor
    · intro h
      obtain ⟨z,hz,hx⟩ := hx
      have hzG : z∉G := fun H=>h (Set.mem_iUnion₂.mpr ⟨z,H,hx⟩)
      exact Set.mem_iUnion₂.mpr ⟨z,Finset.mem_sdiff.mpr ⟨hz,hzG⟩,hx⟩
    · intro H H'
      obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp H
      obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp H'
      have hne : z≠y := fun e=>(Finset.mem_sdiff.mp hz).2 (e ▸ hy)
      exact Set.disjoint_left.mp (mesh_disjoint hr (mem_univ _) (mem_univ _) hne) hx hxy
  change (ν (finiteCover G (mesh r))ᶜ).toReal=∑ z∈B,ν.real (mesh r z)
  refine (congrArg ENNReal.toReal (measure_congr hA)).trans ?_
  have hD : (B : Set (Addr V)).PairwiseDisjoint (mesh r) :=
    fun z _ y _ hne=>mesh_disjoint hr (mem_univ _) (mem_univ _) hne
  change (ν (⋃ z∈B,mesh r z)).toReal=_
  rw [measure_biUnion_finset hD (fun z _=>mesh_measurable r z),
    ENNReal.toReal_sum (fun _ _=>measure_ne_top ν _)]
  rfl

theorem good_cover_of_lacunary_negative_tests (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hB : ∀ᵐ x ∂ν,‖x‖≤R)
    (ξ : ℕ→V) (w : ℕ→ℂ) (hw : ∀ j,‖w j‖=1) (hL : ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖) (hFirst : 4≤‖ξ 0‖)
    {Q b : ℝ} (hQ : 1<Q) (hU : ∀ j,‖ξ (j+1)‖≤Q*‖ξ j‖)
    (hb : 0<b) (hb₁ : b≤1)
    (hMoment : ∀ n : ℕ,
      (∫ x,phaseTest (phaseMode ξ (fun j : Fin n=>w j)) (-b/8) x ∂ν)≤(1-b^2/16)^n) :
    ∃ C>0,∃ D>0,∀ᶠ r : ℝ in 𝓝[>] 0,∃ A : Finset (Addr V),
      let δ : ℝ := b^2/(64*Real.log Q)
      (A.card:ℝ)≤C*r^(δ-(finrank ℝ V:ℝ)) ∧
      ν.real (finiteCover A (mesh r))ᶜ≤D*r^δ := by
  classical
  obtain ⟨c,hc,D,H⟩ := good_bad_cells_uniform_phase_bounds ν hR hB
  have hf : 0<‖ξ 0‖ := (by norm_num : (0:ℝ)<4).trans_le hFirst
  have hQ' : 0<Real.log Q := Real.log_pos hQ
  let δ : ℝ := b^2/(64*Real.log Q)
  have hδ : 0<δ := div_pos (pow_pos hb _) (mul_pos (by norm_num) hQ')
  let E := Real.exp (δ*Real.log ‖ξ 0‖)
  have hE : 0<E := Real.exp_pos _
  refine ⟨(Real.exp (2*D)/c)*E, mul_pos (div_pos (Real.exp_pos _) hc) hE,E,hE,?_⟩
  have hCut : ∀ᶠ r : ℝ in 𝓝[>] 0,r<min 1 ‖ξ 0‖⁻¹ :=
    (gt_mem_nhds (lt_min zero_lt_one (inv_pos.mpr hf))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hCut,(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin)] with r hr hr₀
  have hr₁ : r≤1 := hr.le.trans (min_le_left _ _)
  have hCut' : ‖ξ 0‖≤r⁻¹ := by
    have HH := inv_anti₀ hr₀ (hr.le.trans (min_le_right _ _))
    rwa [inv_inv] at HH
  obtain ⟨n,hN,hFreq⟩ := many_peaks_below_cutoff ξ hQ hf hCut' hU
  let Y := phaseMode ξ (fun j : Fin n=>w j)
  let G := goodCells ν R r Y b
  obtain ⟨hg,hh⟩ := H ξ (fun j : Fin n=>w j) (fun j=>hw j) hL hFirst hr₀ hr₁ hb.le hb₁ hFreq (hMoment n)
  have hN' := mul_le_mul_of_nonneg_right hN (show 0≤b^2/64 by positivity)
  rw [Real.log_div (inv_pos.mpr hr₀).ne' hf.ne',Real.log_inv] at hN'
  have ee : (-Real.log r-Real.log ‖ξ 0‖)/Real.log Q*(b^2/64)=
      -δ*Real.log r-δ*Real.log ‖ξ 0‖ := by unfold δ; ring
  rw [ee] at hN'
  have hBad : Real.exp (-(n:ℝ)*b^2/64)≤E*r^δ := by
    have H := Real.exp_le_exp.mpr (show -(n:ℝ)*b^2/64≤δ*Real.log ‖ξ 0‖+Real.log r*δ from by
      linarith only [hN'])
    rwa [Real.exp_add,←Real.rpow_def_of_pos hr₀] at H
  refine ⟨G,?_ ,?_⟩
  · have H := (le_div_iff₀ (mul_pos hc (pow_pos hr₀ _))).mpr hg
    have he : Real.exp (2*D-(n:ℝ)*b^2/64)=Real.exp (2*D)*Real.exp (-(n:ℝ)*b^2/64) := by
      rw [show 2*D-(n:ℝ)*b^2/64=2*D+ (-(n:ℝ)*b^2/64) by ring,Real.exp_add]
    rw [he] at H
    have h := H.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBad (Real.exp_pos (2*D)).le) (mul_nonneg hc.le (pow_nonneg hr₀.le _)))
    change _≤(Real.exp (2*D)/c)*E*r^(δ-(finrank ℝ V:ℝ))
    refine h.trans_eq ?_
    rw [Real.rpow_sub hr₀,Real.rpow_natCast]
    rw [div_mul_eq_div_div]
    ring
  · rw [good_cover_complement_mass ν hr₀ hB]
    exact hh.trans hBad

#print axioms good_cover_of_lacunary_negative_tests
end PeakFlat.LacunaryGoodCovers
