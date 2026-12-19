import PeakFlat.FiniteRenyiOrders
import PeakFlat.MultiCollisionCap
import PeakFlat.MeshShannonCollision

/-! Every finite real order above one is bounded below by a suitable
integer order, whose actual cell coincidence moment is controlled
by the strength-two independent difference array. -/
noncomputable section
namespace PeakFlat.MeshRenyiCollision
open MeasureTheory Measure Metric Set Filter Topology Finset Module
open PeakFlat.ActualMeshRate PeakFlat.EuclideanGrid PeakFlat.MeshMaxMass
  PeakFlat.MultiCollisionBlocks PeakFlat.MultiCollisionLaw PeakFlat.MultiCollisionCap
  PeakFlat.MeshShannonCollision PeakFlat.FiniteRenyiOrders PeakFlat.EntropyBarrier
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]

def meshRenyi (ν : Measure V) (R r q : ℝ) :=
  renyi (occupied ν R r) (fun z=>ν.real (mesh r z)) q

omit [CompleteSpace V] in
theorem mesh_renyi_le_shannon (ν : Measure V) [IsProbabilityMeasure ν] {R r q : ℝ}
    (hr : 0<r) (hq : 1<q) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    meshRenyi ν R r q≤meshEntropy ν R r :=
  renyi_le_shannon _ _ hq (fun _ hz=>occupied_positive ν hz) (occupied_probability_sum ν hr hBound)

omit [CompleteSpace V] in
theorem mesh_renyi_antitone (ν : Measure V) [IsProbabilityMeasure ν] {R r q t : ℝ}
    (hr : 0<r) (hq : 1<q) (hqt : q≤t) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    meshRenyi ν R r t≤meshRenyi ν R r q :=
  renyi_antitone _ _ hq hqt (fun _ hz=>occupied_positive ν hz) (occupied_probability_sum ν hr hBound)

omit [CompleteSpace V] [BorelSpace V] in
theorem mesh_renyi_nonneg (ν : Measure V) [IsProbabilityMeasure ν] (R r : ℝ)
    {q : ℝ} (hq : 1<q) (hMass : ∑ z∈occupied ν R r,ν.real (mesh r z)=1) :
    0≤meshRenyi ν R r q := by
  let B := occupied ν R r
  let p (z : Addr V) := ν.real (mesh r z)
  have hp (z : Addr V) : 0≤p z ∧ p z≤1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have h : ∑ z∈B,(p z)^q≤1 := by
    rw [←hMass]
    apply sum_le_sum
    intro z hz
    exact (Real.rpow_le_rpow_of_exponent_ge (occupied_positive ν hz) (hp z).2 hq.le).trans_eq (Real.rpow_one _)
  have h' : 0≤∑ z∈B,(p z)^q := sum_nonneg (fun z _=>Real.rpow_nonneg (hp z).1 _)
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos h' h)) (sub_nonneg.mpr hq.le)

theorem integer_renyi_entropy_from_multi_ball (ν : Measure V) [IsProbabilityMeasure ν]
    {R C s : ℝ} (hBound : ∀ᵐ x ∂ν,‖x‖≤R) (hC : 0<C) (k : ℕ) (hk : 0<k)
    (hBall : ∀ ρ∈Ioc (0:ℝ) 1,(multiDifference ν k).real (closedBall (0:Output k V) ρ)≤C*ρ^s) :
    ∃ B : ℝ,∀ᶠ r : ℝ in 𝓝[>] 0,s/(k:ℝ)*Real.log r⁻¹-B≤meshRenyi ν R r ((k:ℝ)+1) := by
  let D := 2*distConstant V*(k:ℝ)
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hD : 0<D := mul_pos (mul_pos (by norm_num) (distConstant_pos V)) hk'
  let A := C*D^s
  have hA : 0<A := mul_pos hC (Real.rpow_pos_of_pos hD _)
  refine ⟨Real.log A/(k:ℝ),?_⟩
  have hTiny : ∀ᶠ r : ℝ in 𝓝[>] 0,r<D⁻¹ :=
    (gt_mem_nhds (inv_pos.mpr hD)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hTiny,(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin)] with r hr hr₀
  have hrad : D*r∈Ioc (0:ℝ) 1 := by
    refine ⟨mul_pos hD hr₀,?_⟩
    have H := mul_le_mul_of_nonneg_left hr.le hD.le
    rwa [mul_inv_cancel₀ hD.ne'] at H
  let T := occupied ν R r
  let p (z : Addr V) := ν.real (mesh r z)
  have hT : ∑ z∈T,(p z)^((k:ℝ)+1)≤A*r^s := by
    have H := (same_mesh_multi_collision ν T k hr₀).trans (hBall _ hrad)
    rw [Real.mul_rpow hD.le hr₀.le,←mul_assoc] at H
    simpa only [←Nat.cast_succ,Real.rpow_natCast,p] using H
  have hM : 0<∑ z∈T,(p z)^((k:ℝ)+1) :=
    positive_power_mass T p _ (fun z hz=>occupied_positive ν hz) (occupied_probability_sum ν hr₀ hBound)
  have hLog := Real.log_le_log hM hT
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hr₀ _).ne',Real.log_rpow hr₀] at hLog
  have h := div_le_div_of_nonneg_right (neg_le_neg hLog) hk'.le
  change s/(k:ℝ)*Real.log r⁻¹-Real.log A/(k:ℝ)≤-Real.log (∑ z∈T,(p z)^((k:ℝ)+1))/((k:ℝ)+1-1)
  rw [add_sub_cancel_right,Real.log_inv]
  refine h.trans' ?_
  ring_nf
  rfl

#print axioms integer_renyi_entropy_from_multi_ball
end PeakFlat.MeshRenyiCollision
