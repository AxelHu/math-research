import ConditionalPowers.OriginalPositiveNet
import ConditionalPowers.OriginalNetAtomic
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal BigOperators
namespace ConditionalPowers.OriginalBorelFrostman
open OriginalFrostmanDyadic OriginalDyadicDecode OriginalDyadicRootContent OriginalCylinderCapacity TubeGridLabels
local instance {b:ℕ}:MetricSpace (ℕ→Bits b):=TopologicalSpace.metrizableSpaceMetric (ℕ→Bits b)
/-- Convert compact positive symbolic capacity back to one ordinary all-centre Euclidean Frostman probability on the actual geometric image (including binary endpoints). -/
theorem transport {b:ℕ} (R:ℝ) (pos:0<R) (i:Index b) (K:Set (ℕ→Bits b)) (cp:IsCompact K)
    {p:ℝ} (hp:0≤p) (pb:p≤b) (live:0<reg (rate p) K):
    ∃ ν:Measure (E b),IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν,x∈decode i R '' K) ∧ ∃ C:ℝ,∀ z r,0<r → r≤1 → ν.real (ball z r)≤C*r^p:=by
  classical
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp cp
  let F:=fun x:K=>decode i R x.val
  have fC:Continuous F:=(OriginalDyadicDecode.continuous i R).comp continuous_subtype_val
  obtain ⟨D,μ,fin,cap⟩:=OriginalNetAtomic.mesh R pos i K (rate_pos p).le (enough b pb) live
  let O:=fun j:E b×ℕ=>F ⁻¹' ball j.1 (side R j.2)
  let bound:=fun j:E b×ℕ=>D*ENNReal.ofReal ((rate p)^j.2)
  obtain ⟨η,e⟩:=OriginalFrostmanCompact.common O (fun _=>isOpen_ball.preimage fC) bound μ (by intro j;filter_upwards [eventually_ge_atTop j.2] with n hn;have h:=cap j.1 j.2 (n-j.2);rwa [show j.2+(n-j.2)=n by omega] at h)
  let ν:Measure (E b):=(η:Measure K).map F
  letI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map fC.measurable.aemeasurable
  have car:∀ᵐ x ∂ν,x∈decode i R '' K:=(ae_map_iff fC.measurable.aemeasurable (cp.image (OriginalDyadicDecode.continuous i R)).measurableSet).mpr (ae_of_all _ fun x=>mem_image_of_mem _ x.property)
  refine ⟨ν,inferInstance,car,max (D.toReal*(2/R)^p) (R⁻¹^p),?_⟩
  intro z r hr _
  by_cases small:r≤R
  · obtain ⟨k,lo,hi⟩:=exists_nat_pow_near_of_lt_one (div_pos hr pos) ((div_le_one pos).mpr small) (by norm_num : 0<(1/2:ℝ)) (by norm_num)
    have sl:r≤side R k:=by have q: r≤(1/2:ℝ)^k*R:=(div_le_iff₀ pos).mp hi;simpa [side,mul_comm] using q
    have sh:(1/2:ℝ)^k≤(2/R)*r:=by rw [div_mul_eq_mul_div,le_div_iff₀ pos];have h:=(lt_div_iff₀ pos).mp lo;rw [pow_succ] at h;nlinarith
    have mass:ν (ball z (side R k))≤D*ENNReal.ofReal ((rate p)^k):=by change (η:Measure K).map F _≤_;rw [Measure.map_apply fC.measurable measurableSet_ball];exact e (z,k)
    have top:=ENNReal.toReal_mono (ENNReal.mul_ne_top fin ENNReal.ofReal_ne_top) mass
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (rate_pos p).le _)] at top
    have rateBound:(rate p)^k≤(2/R)^p*r^p:=by rw [←rate_at,←Real.mul_rpow (by positivity) hr.le];exact Real.rpow_le_rpow (by positivity) sh hp
    calc
      ν.real (ball z r) ≤ ν.real (ball z (side R k)):=measureReal_mono (ball_subset_ball sl)
      _ ≤ D.toReal*((rate p)^k):=top
      _ ≤ (D.toReal*(2/R)^p)*r^p:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left rateBound ENNReal.toReal_nonneg
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)
  · have one:1≤(R⁻¹*r)^p:=Real.one_le_rpow (by rw [←div_eq_inv_mul,le_div_iff₀ pos];linarith) hp
    rw [Real.mul_rpow (inv_nonneg.mpr pos.le) hr.le] at one
    exact (show ν.real (ball z r)≤1 by simpa using measureReal_mono (μ:=ν) (subset_univ (ball z r))).trans (one.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)))
/-- No compact approximation, finite Hausdorff slice, exact-dimensional law, or external Frostman theorem is assumed. -/
theorem probability {b:ℕ} {B:Set (E b)} (mB:MeasurableSet B) {p:ℝ≥0} (lt:(p:ℝ≥0∞)<dimH B):
    ∃ ν:Measure (E b),IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν,x∈B) ∧ ∃ C:ℝ,∀ z r,0<r → r≤1 → ν.real (ball z r)≤C*r^(p:ℝ):=by
  have ambient:dimH B≤(b:ℝ≥0∞):=by
    refine (dimH_mono (subset_univ B)).trans_eq ?_;rw [Real.dimH_univ_eq_finrank];simp [E]
  have pb:(p:ℝ)≤b:=by have le: (p:ℝ≥0∞)≤(b:ℝ≥0∞):=lt.le.trans ambient;exact_mod_cast le
  have mass:hausdorffMeasure (p:ℝ) B≠0:=by rw [hausdorffMeasure_of_lt_dimH lt];exact ENNReal.top_ne_zero
  obtain ⟨R,i,pos,live⟩:=OriginalPositiveNet.positive p.2 pb mass
  let S:=decode i R ⁻¹' B
  have mS:MeasurableSet S:=(OriginalDyadicDecode.continuous i R).measurable mB
  let q:=rate (p:ℝ)
  let t:=reg q S/2
  have ht:ENNReal.ofReal t<(OriginalDyadicOpen.net (rate_pos _).le (enough b pb)).mass S:=by
    change ENNReal.ofReal t<ENNReal.ofReal (reg q S);exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by dsimp [t];exact (half_pos live).le) |>.mpr (half_lt_self live)
  obtain ⟨K,sub,cp,high⟩:=OriginalDyadicOpen.analytic (rate_pos _).le (enough b pb) mS.analyticSet ht
  have positive:0<reg q K:=by
    apply ENNReal.ofReal_pos.mp;exact (ENNReal.ofReal_pos.mpr (half_pos live)).trans_le high
  obtain ⟨ν,pr,car,C,cap⟩:=transport R pos i K cp p.2 pb positive
  exact ⟨ν,pr,car.mono (by rintro _ ⟨x,hx,rfl⟩;exact sub hx),C,cap⟩
/-- Exactly the formerly external Borel input of the global Grassmann exception theorem. -/
theorem original {b:ℕ} (d:ℕ) (B:Set (E b)) (mB:MeasurableSet B) (lt:(d:ℝ≥0∞)<dimH B):
    ∃ ν:Measure (E b),IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν,x∈B) ∧ ∃ C γ:ℝ,0<γ ∧ ∀ z r,0<r → r≤1 → ν.real (ball z r)≤C*r^((d:ℝ)+γ):=by
  obtain ⟨p,dp,pd⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp lt
  obtain ⟨ν,pr,car,C,cap⟩:=probability mB pd
  have less:(d:ℝ)<(p:ℝ):=by exact_mod_cast dp
  exact ⟨ν,pr,car,C,(p:ℝ)-d,sub_pos.mpr less,by simpa using cap⟩
#print axioms transport
#print axioms probability
#print axioms original
end ConditionalPowers.OriginalBorelFrostman
