import PeakFlat.MeshMaxMass
import PeakFlat.FourierCollision

/-! Pair collisions genuinely lower-bound the Shannon mesh entropy.
The ambient upper bound is obtained from the same occupied cells. -/
noncomputable section
namespace PeakFlat.MeshShannonCollision
open MeasureTheory Measure Metric Set Filter Topology Finset Module
open PeakFlat.ActualMeshRate PeakFlat.EuclideanGrid PeakFlat.MeshMaxMass
  PeakFlat.FourierCollision PeakFlat.EntropyBarrier
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def meshPairCollision (ν : Measure V) (R r : ℝ) :=
  ∑ z∈occupied ν R r,(ν.real (mesh r z))^2

theorem pair_collision_from_matching_cells (ν : Measure V) [IsProbabilityMeasure ν]
    (B : Finset (Addr V)) {r : ℝ} (hr : 0<r) :
    (∑ z∈B,(ν.real (mesh r z))^2)≤
      (differenceLaw ν).real (closedBall (0:V) (2*distConstant V*r)) := by
  let S (z : Addr V) := mesh r z ×ˢ mesh r z
  let U := closedBall (0:V) (2*distConstant V*r)
  have hD : (B:Set (Addr V)).PairwiseDisjoint S := by
    intro z _ w _ hzw
    change Disjoint (S z) (S w)
    rw [Set.disjoint_left]
    intro x hz hw
    exact disjoint_left.mp (mesh_disjoint hr (mem_univ _) (mem_univ _) hzw) hz.1 hw.1
  have hSub : (⋃ z∈B,S z)⊆(fun x : V×V=>x.1-x.2) ⁻¹' U := by
    intro x hx
    obtain ⟨z,_hz,hx⟩ := Set.mem_iUnion₂.mp hx
    have h₁ := mesh_distance hr z x.1 hx.1
    have h₂ := mesh_distance hr z x.2 hx.2
    have hTri := dist_triangle x.1 (corner r z) x.2
    rw [dist_comm x.1 (corner r z),dist_eq_norm x.1 x.2] at hTri
    exact mem_closedBall_zero_iff.mpr (by linarith only [h₁,h₂,hTri])
  have H : ν.prod ν (⋃ z∈B,S z)≤differenceLaw ν U := by
    rw [differenceLaw,Measure.map_apply (by fun_prop) measurableSet_closedBall]
    exact measure_mono hSub
  rw [measure_biUnion_finset hD (fun z _=>(mesh_measurable r z).prod (mesh_measurable r z))] at H
  simp only [S,Measure.prod_prod,←pow_two] at H
  have h := ENNReal.toReal_mono (measure_ne_top _ _) H
  rw [ENNReal.toReal_sum (fun z _=>ENNReal.pow_ne_top (measure_ne_top _ _))] at h
  simpa only [ENNReal.toReal_pow,←measureReal_def] using h

private theorem matching_cell_prob_positive (ν : Measure V) [IsProbabilityMeasure ν]
    {R r : ℝ} (hr : 0<r) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    0<meshPairCollision ν R r := by
  let B := occupied ν R r
  have hm := occupied_probability_sum ν hr hBound
  have hB : B.Nonempty := by
    by_contra h
    have H := Finset.not_nonempty_iff_eq_empty.mp h
    rw [show occupied ν R r=B from rfl,H,Finset.sum_empty] at hm
    exact zero_ne_one hm
  exact sum_pos (fun z hz=>pow_pos (occupied_positive ν hz) _) hB

theorem shannon_entropy_ge_collision (ν : Measure V) [IsProbabilityMeasure ν]
    {R r : ℝ} (hr : 0<r) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    -Real.log (meshPairCollision ν R r)≤meshEntropy ν R r := by
  let B := occupied ν R r
  let p (z : Addr V) := ν.real (mesh r z)
  have hp (z : Addr V) (hz : z∈B) : 0<p z := occupied_positive ν hz
  have H := finite_entropy_against_positive_test B p (fun z=>p z^2) hp
    (occupied_probability_sum ν hr hBound) (fun z hz=>pow_pos (hp z hz) _)
  simp only [Real.log_pow,entropy,Nat.cast_ofNat] at H
  have he : (∑ z∈B,p z*(2*Real.log (p z)))=2*(∑ z∈B,p z*Real.log (p z)) := by
    simp only [Finset.mul_sum]
    exact sum_congr rfl (fun _ _=>by ring)
  rw [he] at H
  change -Real.log (∑ z∈B,(p z)^2)≤-(∑ z∈B,p z*Real.log (p z))
  linarith only [H]

theorem shannon_entropy_ambient (ν : Measure V) [IsProbabilityMeasure ν] {R : ℝ}
    (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    ∃ C : ℝ,∀ r∈Ioc (0:ℝ) 1,meshEntropy ν R r≤(finrank ℝ V:ℝ)*Real.log r⁻¹+C := by
  let C := volume.real (closedBall (0:V) (R+2*distConstant V))
  refine ⟨Real.log C,?_⟩
  intro r hr
  let B := occupied ν R r
  let p (z : Addr V) := ν.real (mesh r z)
  have hm := occupied_probability_sum ν hr.1 hBound
  have hB : 0<(B.card:ℝ) := by
    by_contra! h
    have he : B.card=0 := Nat.le_zero.mp (by exact_mod_cast h)
    rw [show occupied ν R r=B from rfl,Finset.card_eq_zero.mp he,Finset.sum_empty] at hm
    exact zero_ne_one hm
  have hU : (B.card:ℝ)*r^finrank ℝ V≤C := occupied_card_volume ν hr.1 hr.2 hBound
  have H := Real.log_le_log (mul_pos hB (pow_pos hr.1 _)) hU
  rw [Real.log_mul hB.ne' (pow_pos hr.1 _).ne',Real.log_pow] at H
  have hTest := finite_entropy_against_positive_test B p (fun _=>1) (fun z hz=>occupied_positive ν hz)
    hm (fun _ _=>zero_lt_one)
  simp only [Real.log_one,mul_zero,sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one] at hTest
  change entropy B p≤_
  rw [Real.log_inv]
  linarith only [H,hTest]

theorem shannon_entropy_from_pair_ball (ν : Measure V) [IsProbabilityMeasure ν] {R C s : ℝ}
    (hBound : ∀ᵐ x ∂ν,‖x‖≤R) (hC : 0<C)
    (hBall : ∀ ρ∈Ioc (0:ℝ) 1,(differenceLaw ν).real (closedBall (0:V) ρ)≤C*ρ^s) :
    ∃ B : ℝ,∀ᶠ r : ℝ in 𝓝[>] 0,s*Real.log r⁻¹-B≤meshEntropy ν R r := by
  let D := 2*distConstant V
  have hD : 0<D := by linarith [distConstant_pos V]
  let A := C*D^s
  have hA : 0<A := mul_pos hC (Real.rpow_pos_of_pos hD _)
  refine ⟨Real.log A,?_⟩
  have hTiny : ∀ᶠ r : ℝ in 𝓝[>] 0,r<D⁻¹ :=
    (gt_mem_nhds (inv_pos.mpr hD)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hTiny,(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin)] with r hr hr₀
  have hrad : D*r∈Ioc (0:ℝ) 1 := by
    refine ⟨mul_pos hD hr₀,?_⟩
    have H := mul_le_mul_of_nonneg_left hr.le hD.le
    rwa [mul_inv_cancel₀ hD.ne'] at H
  have H : meshPairCollision ν R r≤A*r^s := by
    have H := (pair_collision_from_matching_cells ν (occupied ν R r) hr₀).trans (hBall _ hrad)
    rw [Real.mul_rpow hD.le hr₀.le,←mul_assoc] at H
    exact H
  have hLog := Real.log_le_log (matching_cell_prob_positive ν hr₀ hBound) H
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hr₀ _).ne',Real.log_rpow hr₀,add_comm] at hLog
  have hE := shannon_entropy_ge_collision ν hr₀ hBound
  rw [Real.log_inv]
  linarith only [hLog,hE]

#print axioms pair_collision_from_matching_cells
#print axioms shannon_entropy_from_pair_ball
end PeakFlat.MeshShannonCollision
