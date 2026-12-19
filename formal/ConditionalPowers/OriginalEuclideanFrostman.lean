import ConditionalPowers.OriginalFrostmanAtomic
import ConditionalPowers.OriginalFrostmanCompact
import ConditionalPowers.OriginalFrostmanSlice
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalEuclideanFrostman
open OriginalFrostmanDyadic TubeGridLabels
/-- Compact Euclidean Frostman's lemma with all centres, proved directly from the geometric definition of Hausdorff measure, including compact sets of infinite Hausdorff measure. -/
theorem compact {b:ℕ} {K:Set (E b)} (cp:IsCompact K) {p:ℝ} (hp:0≤p) (mass:hausdorffMeasure p K≠0):
    ∃ ν:Measure (E b),IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν,x∈K) ∧ ∃ C:ℝ,∀ x r,0<r → r≤1 → ν.real (ball x r)≤C*r^p:=by
  classical
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp cp
  obtain ⟨R,D,μ,pos,dFin,cap⟩:=OriginalFrostmanAtomic.mesh hp mass
  let O:=fun i:E b×ℕ=>(Subtype.val:K→E b) ⁻¹' ball i.1 (side R i.2)
  let lim:=fun i:E b×ℕ=>D*ENNReal.ofReal ((((b:ℝ)+1)*side R i.2)^p)
  obtain ⟨η,e⟩:=OriginalFrostmanCompact.common O (fun _=>isOpen_ball.preimage continuous_subtype_val) lim μ (by
    intro i;filter_upwards [eventually_ge_atTop i.2] with n hn
    have eq:i.2+(n-i.2)=n:=by omega
    have h:=cap i.1 i.2 (n-i.2);rwa [eq] at h)
  let ν:Measure (E b):=(η:Measure K).map Subtype.val
  letI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  have car:∀ᵐ x ∂ν,x∈K:=(ae_map_iff measurable_subtype_coe.aemeasurable cp.measurableSet).mpr (ae_of_all _ fun x=>x.property)
  refine ⟨ν,inferInstance,car,max (D.toReal*(2*((b:ℝ)+1))^p) (R⁻¹^p),?_⟩
  intro z r hr _
  by_cases small:r≤R
  · obtain ⟨k,lo,hi⟩:=exists_nat_pow_near_of_lt_one (div_pos hr pos) ((div_le_one pos).mpr small) (by norm_num : 0<(1/2:ℝ)) (by norm_num)
    have sl:r≤side R k:=by have q: r≤(1/2:ℝ)^k*R:=(div_le_iff₀ pos).mp hi;simpa [side,mul_comm] using q
    have sr:side R k≤2*r:=by have q:= (lt_div_iff₀ pos).mp lo;rw [pow_succ] at q;dsimp [side];nlinarith
    have mass':ν (ball z (side R k))≤D*ENNReal.ofReal ((((b:ℝ)+1)*side R k)^p):=by
      change (η:Measure K).map Subtype.val (ball z (side R k))≤_;rw [Measure.map_apply measurable_subtype_coe measurableSet_ball];exact e (z,k)
    have bd:=ENNReal.toReal_mono (ENNReal.mul_ne_top dFin ENNReal.ofReal_ne_top) mass'
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg (by positivity) (side_pos pos _).le) _)] at bd
    have q:(((b:ℝ)+1)*side R k)^p≤(2*((b:ℝ)+1))^p*r^p:=by
      rw [←Real.mul_rpow (by positivity) hr.le]
      apply Real.rpow_le_rpow (mul_nonneg (by positivity) (side_pos pos _).le) _ hp
      nlinarith [mul_le_mul_of_nonneg_left sr (show 0≤(b:ℝ)+1 by positivity)]
    calc
      ν.real (ball z r) ≤ ν.real (ball z (side R k)):=measureReal_mono (ball_subset_ball sl)
      _ ≤ D.toReal*((((b:ℝ)+1)*side R k)^p):=bd
      _ ≤ (D.toReal*(2*((b:ℝ)+1))^p)*r^p:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left q ENNReal.toReal_nonneg
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)
  · have one:1≤(R⁻¹*r)^p:=Real.one_le_rpow (by rw [←div_eq_inv_mul,le_div_iff₀ pos];linarith) hp
    rw [Real.mul_rpow (inv_nonneg.mpr pos.le) hr.le] at one
    exact (show ν.real (ball z r)≤1 by simpa using measureReal_mono (μ:=ν) (subset_univ (ball z r))).trans (one.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)))
/-- For arbitrary Borel K the remaining input is now only compact approximation of Hausdorff dimension, with no probability, capacities or ball estimates in its interface. -/
theorem borel {b:ℕ} (d:ℕ) (compactApprox:∀ B:Set (E b),MeasurableSet B → (d:ℝ≥0∞)<dimH B → ∃ K⊆B,IsCompact K ∧ (d:ℝ≥0∞)<dimH K):
    ∀ B:Set (E b),MeasurableSet B → (d:ℝ≥0∞)<dimH B → ∃ ν:Measure (E b),IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν,x∈B) ∧
    ∃ C γ:ℝ,0<γ ∧ ∀ x r,0<r → r≤1 → ν.real (ball x r)≤C*r^((d:ℝ)+γ):=by
  intro B mB hd
  obtain ⟨K,sub,cp,lt⟩:=compactApprox B mB hd
  obtain ⟨p,dp,pd⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp lt
  have mass:hausdorffMeasure (p:ℝ) K≠0:=by rw [hausdorffMeasure_of_lt_dimH pd];exact ENNReal.top_ne_zero
  obtain ⟨ν,prob,car,C,cap⟩:=compact cp p.2 mass
  have dr:(d:ℝ)<(p:ℝ):=by exact_mod_cast dp
  exact ⟨ν,prob,car.mono (fun _ hi=>sub hi),C,(p:ℝ)-d,sub_pos.mpr dr,by simpa using cap⟩
/-- The same all-centre Frostman conclusion for any sigma-compact Euclidean exceptional set is unconditional. -/
theorem sigmaCompact {b:ℕ} {S:Set (E b)} (sc:IsSigmaCompact S) {p:ℝ≥0} (lt:(p:ℝ≥0∞)<dimH S):
    ∃ ν:Measure (E b),IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν,x∈S) ∧ ∃ C:ℝ,∀ x r,0<r → r≤1 → ν.real (ball x r)≤C*r^(p:ℝ):=by
  obtain ⟨K,cp,e⟩:=sc
  rw [←e,dimH_iUnion] at lt
  obtain ⟨n,h⟩:=lt_iSup_iff.mp lt
  have mass:hausdorffMeasure (p:ℝ) (K n)≠0:=by rw [hausdorffMeasure_of_lt_dimH h];exact ENNReal.top_ne_zero
  obtain ⟨ν,pr,car,c,cap⟩:=compact (cp n) p.2 mass
  exact ⟨ν,pr,car.mono (fun _ hi=>e ▸ mem_iUnion.mpr ⟨n,hi⟩),c,cap⟩
#print axioms sigmaCompact
#print axioms compact
#print axioms borel
end ConditionalPowers.OriginalEuclideanFrostman
