import PeakFlat.ActualMeshRate
import PeakFlat.ActualSpectrumPackingLower

/-! The actual order-infinity mesh entropy is controlled by balls
and by the genuine finite occupied-cell count. -/
noncomputable section
namespace PeakFlat.MeshMaxMass
open MeasureTheory Measure Metric Set Filter Topology Finset Module
open PeakFlat.EuclideanGrid PeakFlat.ActualSpectrumPackingLower
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def maxMass (ν : Measure V) (r : ℝ) : ℝ :=
  sSup (Set.range (fun z : Addr V=>ν.real (mesh r z)))

def meshInfinityEntropy (ν : Measure V) (r : ℝ) : ℝ :=
  -Real.log (maxMass ν r)

omit [BorelSpace V] in
theorem max_mass_le_one (ν : Measure V) [IsProbabilityMeasure ν] (r : ℝ) :
    maxMass ν r≤1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  exact measureReal_le_one

omit [BorelSpace V] in
theorem mass_le_max_mass (ν : Measure V) [IsProbabilityMeasure ν] (r : ℝ) (z : Addr V) :
    ν.real (mesh r z)≤maxMass ν r :=
  le_csSup ⟨1,by rintro _ ⟨j,rfl⟩; exact measureReal_le_one⟩ ⟨z,rfl⟩

theorem occupied_probability_sum (ν : Measure V) [IsProbabilityMeasure ν] {R r : ℝ}
    (hr : 0<r) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    (∑ z∈occupied ν R r,ν.real (mesh r z))=1 := by
  let F := occupied ν R r
  have hDisj : (F:Set (Addr V)).PairwiseDisjoint (mesh r) :=
    fun z _ y _ hne=>mesh_disjoint hr (mem_univ _) (mem_univ _) hne
  have hCover : (⋃ z∈F,mesh r z)=ᵐ[ν] Set.univ :=
    (occupied_cover ν hr hBound).mono (fun x hx=>by
      apply propext
      change x∈(⋃ z∈F,mesh r z) ↔ True
      obtain ⟨z,hz,hm⟩ := hx
      exact iff_true_intro (Set.mem_iUnion₂.mpr ⟨z,hz,hm⟩))
  have hm : ν (⋃ z∈F,mesh r z)=1 := (measure_congr hCover).trans measure_univ
  change (∑ z∈F,(ν (mesh r z)).toReal)=1
  rw [←ENNReal.toReal_sum (fun z _=>measure_ne_top ν _),
    ←measure_biUnion_finset hDisj (fun z _=>mesh_measurable r z),hm,ENNReal.toReal_one]

theorem occupied_card_volume (ν : Measure V) {R r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    ((occupied ν R r).card:ℝ)*r^(finrank ℝ V)≤
      volume.real (closedBall (0:V) (R+2*distConstant V)) := by
  let F := occupied ν R r
  have hDisj : (F:Set (Addr V)).PairwiseDisjoint (mesh r) :=
    fun z _ y _ hne=>mesh_disjoint hr (mem_univ _) (mem_univ _) hne
  have hBall : volume (closedBall (0:V) (R+2*distConstant V))≠⊤ :=
    ((isCompact_closedBall _ _).measure_lt_top).ne
  have hM : volume.real (⋃ z∈F,mesh r z)≤_ :=
    measureReal_mono (fun x hx=>by
      obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp hx
      exact occupied_cell_local ν hr hr₁ hBound hz hx) hBall
  have hFin (z : Addr V) (hz : z∈F) : volume (mesh r z)≠⊤ :=
    ((measure_mono (occupied_cell_local ν hr hr₁ hBound hz)).trans_lt hBall.lt_top).ne
  rw [measureReal_def,measure_biUnion_finset hDisj (fun z _=>mesh_measurable r z),
    ENNReal.toReal_sum hFin] at hM
  simpa only [←measureReal_def,mesh_volume hr,Finset.sum_const,nsmul_eq_mul] using hM

theorem max_mass_floor (ν : Measure V) [IsProbabilityMeasure ν] {R r : ℝ}
    (hr : 0<r) (hr₁ : r≤1) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    r^finrank ℝ V≤volume.real (closedBall (0:V) (R+2*distConstant V))*maxMass ν r := by
  have h₀ : 0≤maxMass ν r :=
    measureReal_nonneg.trans (mass_le_max_mass ν r (fun _=>0))
  have h : 1≤((occupied ν R r).card:ℝ)*maxMass ν r := by
    rw [←occupied_probability_sum ν hr hBound,←nsmul_eq_mul,←Finset.sum_const]
    exact sum_le_sum (fun z _=>mass_le_max_mass ν r z)
  have h' := occupied_card_volume ν hr hr₁ hBound
  have hPow : 0≤r^finrank ℝ V := pow_nonneg hr.le _
  nlinarith only [mul_le_mul_of_nonneg_right h hPow,mul_le_mul_of_nonneg_right h' h₀]

theorem entropy_upper_from_occupied (ν : Measure V) [IsProbabilityMeasure ν] {R : ℝ}
    (hR : 0≤R) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    ∃ C : ℝ,∀ r ∈ Ioc (0:ℝ) 1,
      meshInfinityEntropy ν r≤(finrank ℝ V:ℝ)*Real.log r⁻¹+C := by
  let A := volume.real (closedBall (0:V) (R+2*distConstant V))
  have hRR : 0<R+2*distConstant V := by linarith [distConstant_pos V]
  have hA : 0<A := ENNReal.toReal_pos
    ((measure_ball_pos volume (0:V) hRR).trans_le (measure_mono ball_subset_closedBall)).ne'
    ((isCompact_closedBall _ _).measure_lt_top).ne
  refine ⟨Real.log A,fun r hr=>?_⟩
  have H := max_mass_floor ν hr.1 hr.2 hBound
  have h := Real.log_le_log (pow_pos hr.1 _) H
  have hN : 0<maxMass ν r := pos_of_mul_pos_right ((pow_pos hr.1 _).trans_le H) hA.le
  rw [Real.log_pow,Real.log_mul hA.ne' hN.ne'] at h
  rw [meshInfinityEntropy,Real.log_inv]
  linarith only [h]

theorem entropy_lower_from_max_ball (ν : Measure V) [IsProbabilityMeasure ν] (R : ℝ)
    (hBound : ∀ᵐ x ∂ν,‖x‖≤R) {C s : ℝ} (hC : 0<C)
    (hBall : ∀ y : V,∀ ρ∈Ioc (0:ℝ) 1,ν.real (closedBall y ρ)≤C*ρ^s) :
    ∃ B : ℝ,∀ᶠ r : ℝ in 𝓝[>] 0,
      s*Real.log r⁻¹-B≤meshInfinityEntropy ν r := by
  let D := distConstant V
  have hD := distConstant_pos V
  let A := C*D^s
  have hA : 0<A := mul_pos hC (Real.rpow_pos_of_pos hD _)
  refine ⟨Real.log A,?_⟩
  have hTiny : ∀ᶠ r : ℝ in 𝓝[>] 0,r<min 1 D⁻¹ :=
    (gt_mem_nhds (lt_min zero_lt_one (inv_pos.mpr hD))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hTiny,(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin)] with r hr hr₀
  have hR₁ : r≤1 := hr.le.trans (min_le_left _ _)
  have hrad : D*r∈Ioc (0:ℝ) 1 := by
    refine ⟨mul_pos hD hr₀,?_⟩
    have h := mul_le_mul_of_nonneg_left (hr.le.trans (min_le_right _ _)) hD.le
    rwa [mul_inv_cancel₀ hD.ne'] at h
  have hMax : maxMass ν r≤A*r^s := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    have hSub : mesh r z⊆closedBall (corner r z) (D*r) := by
      intro x hx
      exact mem_closedBall.mpr (by simpa only [dist_comm x (corner r z)] using mesh_distance hr₀ z x hx)
    have H := (measureReal_mono hSub (measure_ne_top _ _)).trans (hBall _ _ hrad)
    rw [Real.mul_rpow hD.le hr₀.le,←mul_assoc] at H
    exact H
  let M := volume.real (closedBall (0:V) (R+2*D))
  have hM : 0≤M := measureReal_nonneg
  have hPos : 0<maxMass ν r := pos_of_mul_pos_right
    ((pow_pos hr₀ _).trans_le (max_mass_floor ν hr₀ hR₁ hBound)) hM
  have H := Real.log_le_log hPos hMax
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hr₀ _).ne',Real.log_rpow hr₀] at H
  rw [Real.log_inv,meshInfinityEntropy]
  linarith only [H]

#print axioms entropy_upper_from_occupied
#print axioms entropy_lower_from_max_ball
end PeakFlat.MeshMaxMass
