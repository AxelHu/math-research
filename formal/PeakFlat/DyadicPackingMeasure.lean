import PeakFlat.DyadicMeshCoverRate
import PeakFlat.HausdorffRate

/-! Euclidean packing dimension in its countable upper-box-cover
formulation, using dyadic meshes. The same convention yields the
positive-mass and full-mass packing dimensions of a probability. -/
noncomputable section
namespace PeakFlat.DyadicPackingMeasure
open MeasureTheory Measure Filter Topology Set Metric Finset Module
open PeakFlat.DyadicMeshCoverRate PeakFlat.EventualFiniteCovers PeakFlat.EuclideanGrid
  PeakFlat.HausdorffRate
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def HasDyadicBoxRate (S : Set V) (s : ℝ) : Prop :=
  ∃ C>0,∀ᶠ n : ℕ in atTop,∃ A : Finset (Addr V),
    S⊆finiteCover A (mesh (dyadic n)) ∧ (A.card:ℝ)≤C*(dyadic n)^(-s)

def HasPackingRate (S : Set V) (s : ℝ) : Prop :=
  0≤s ∧ ∃ T : ℕ→Set V,S⊆⋃ i,T i ∧ ∀ i,HasDyadicBoxRate (T i) s

def packingDim (S : Set V) : ℝ := sInf {s : ℝ | HasPackingRate S s}

def packingLowerDim (ν : Measure V) : ℝ :=
  sInf (packingDim '' {S : Set V | 0<ν S})

def packingUpperDim (ν : Measure V) : ℝ :=
  sInf (packingDim '' {S : Set V | ν S=1})

omit [MeasurableSpace V] [BorelSpace V] in
theorem closed_ball_cover_by_candidates {R r : ℝ} (hr : 0<r) :
    closedBall (0:V) R⊆finiteCover (candidates R r) (mesh r) := by
  intro x hx
  have hx' : ‖x‖≤R := mem_closedBall_zero_iff.mp hx
  exact Set.mem_iUnion₂.mpr ⟨idx r x,idx_mem_candidates x hr hx',mesh_contains_idx hr x⟩

theorem candidates_volume_bound {R r : ℝ} (hR : 0≤R) (hr : 0<r) (hr₁ : r≤1) :
    ((candidates (V:=V) R r).card:ℝ)*r^finrank ℝ V≤(2*R+2)^finrank ℝ V := by
  let B := candidates (V:=V) R r
  let U : Set (Ind V→ℝ) := Set.pi Set.univ (fun _=>Set.Ico (-R-1) (R+1))
  have hU : MeasurableSet U := MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ico)
  have hFinU : volume U≠⊤ := by
    rw [show U=Set.pi Set.univ (fun _ : Ind V=>Set.Ico (-R-1) (R+1)) from rfl,Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top (fun _ _=>ENNReal.ofReal_ne_top)
  have hSub : (⋃ z∈B,mesh r z)⊆coord ⁻¹' U := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp hx
    change coord x ∈ U
    have Hz := hz
    simp only [B,candidates,Set.Finite.mem_toFinset] at Hz
    change ∀ i : Ind V,z i∈Set.Icc ⌊-R/r⌋ ⌊R/r⌋ at Hz
    have Hx := Set.mem_univ_pi.mp hx
    apply Set.mem_univ_pi.mpr
    intro i
    have hZ := Hz i
    have hCastL : ((⌊-R/r⌋:ℤ):ℝ)≤(z i:ℝ) := by exact_mod_cast hZ.1
    have hCastU : (z i:ℝ)≤((⌊R/r⌋:ℤ):ℝ) := by exact_mod_cast hZ.2
    have hLi : (-R/r)<(z i:ℝ)+1 :=
      (Int.lt_floor_add_one _).trans_le (add_le_add_left hCastL 1)
    have hUi : (z i:ℝ)≤R/r := hCastU.trans (Int.floor_le _)
    have HLi := (div_lt_iff₀ hr).mp hLi
    have HUi := (le_div_iff₀ hr).mp hUi
    have HX := Hx i
    change r*(z i:ℝ)≤coord x i ∧ coord x i<r*((z i:ℝ)+1) at HX
    change -R-1≤coord x i ∧ coord x i<R+1
    constructor <;> nlinarith only [HLi,HUi,HX.1,HX.2,hr₁]
  have hFin : volume (coord (V:=V) ⁻¹' U)≠⊤ := by
    rwa [coord_measurePreserving.measure_preimage hU.nullMeasurableSet]
  have H := measureReal_mono hSub hFin
  have hDis : (B:Set (Addr V)).PairwiseDisjoint (mesh r) :=
    fun z _ y _ ne=>mesh_disjoint hr (mem_univ _) (mem_univ _) ne
  have hf (z : Addr V) (hz : z∈B) : volume (mesh r z)≠⊤ :=
    ((measure_mono (show mesh r z⊆coord ⁻¹' U from fun x hx=>hSub (Set.mem_iUnion₂.mpr ⟨z,hz,hx⟩))).trans_lt hFin.lt_top).ne
  rw [measureReal_def,measure_biUnion_finset hDis (fun z _=>mesh_measurable r z),
    ENNReal.toReal_sum hf,measureReal_def,coord_measurePreserving.measure_preimage hU.nullMeasurableSet] at H
  unfold U at H
  rw [Real.volume_pi_Ico_toReal (fun i=>by linarith only [hR])] at H
  simpa only [←measureReal_def,mesh_volume hr,Finset.sum_const,nsmul_eq_mul,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,show R+1-(-R-1)=2*R+2 by ring] using H

theorem ball_has_dyadic_rate {R : ℝ} (hR : 0≤R) :
    HasDyadicBoxRate (closedBall (0:V) R) (finrank ℝ V) := by
  refine ⟨(2*R+2)^finrank ℝ V,pow_pos (by positivity) _,Eventually.of_forall (fun n=>?_ )⟩
  have hr := dyadic_pos n
  have hr₁ : dyadic n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨candidates R (dyadic n),closed_ball_cover_by_candidates hr,?_⟩
  have H := (le_div_iff₀ (pow_pos hr _)).mpr (candidates_volume_bound (V:=V) hR hr hr₁)
  rw [Real.rpow_neg hr.le,Real.rpow_natCast]
  exact H

theorem ambient_has_packing_rate (S : Set V) :
    HasPackingRate S (finrank ℝ V) := by
  refine ⟨Nat.cast_nonneg _,fun n=>closedBall (0:V) n,?_ ,fun n=>ball_has_dyadic_rate (Nat.cast_nonneg n)⟩
  intro x _
  obtain ⟨n,hn⟩ := exists_nat_ge ‖x‖
  exact mem_iUnion.mpr ⟨n,mem_closedBall_zero_iff.mpr hn⟩

theorem packed_dim_bounds (S : Set V) :
    0≤packingDim S ∧ packingDim S≤finrank ℝ V := by
  have hN : {s : ℝ | HasPackingRate S s}.Nonempty := ⟨_,ambient_has_packing_rate S⟩
  have h0 : ∀ x∈{s : ℝ | HasPackingRate S s},0≤x := fun _ hx=>hx.1
  exact ⟨le_csInf hN h0,csInf_le ⟨0,h0⟩ (ambient_has_packing_rate S)⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem full_dyadic_cover_has_packing_rate (A : ℕ→Finset (Addr V)) (N : ℕ) {C s : ℝ}
    (hC : 0<C) (hs : 0≤s) (hA : ∀ n,(A n).card≤C*(dyadic (n+N))^(-s)) :
    HasPackingRate (fullCover A (fun n=>mesh (dyadic (n+N)))) s := by
  refine ⟨hs,fun M=>eventualCover A (fun n=>mesh (dyadic (n+N))) M,subset_rfl,?_⟩
  intro M
  refine ⟨C,hC,(eventually_ge_atTop (N+M)).mono (fun n hn=>?_ )⟩
  let k := n-N
  have hk : k+N=n := Nat.sub_add_cancel (by omega)
  have hk' : M≤k := by omega
  refine ⟨A k,?_ ,?_⟩
  · rw [←hk]
    intro x h
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (eventualCover_subset A (fun n=>mesh (dyadic (n+N))) hk' h)
    exact Set.mem_iUnion₂.mpr ⟨z,z.2,hz⟩
  · rw [←hk]
    exact hA k

#print axioms ball_has_dyadic_rate
#print axioms full_dyadic_cover_has_packing_rate
end PeakFlat.DyadicPackingMeasure
