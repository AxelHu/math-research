import PeakFlat.GoodBadMeshCells
import PeakFlat.MeshSubunitDimensions

/-! The two group sums preserve both the exponentially small count
of good cells and the exponentially small total mass of bad cells. -/
noncomputable section
namespace PeakFlat.SubunitCellEntropyFromTests
open MeasureTheory Measure Set Finset Real Module Metric Topology Filter
open PeakFlat.GoodBadMeshCells PeakFlat.MeshMaxMass PeakFlat.EuclideanGrid
  PeakFlat.SubunitPhaseGroups PeakFlat.MeshRenyiCollision PeakFlat.FiniteRenyiOrders
  PeakFlat.SubunitRenyiOrders PeakFlat.FrequentPeaks PeakFlat.ActualRieszCells PeakFlat.PhaseTestTail
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem two_group_power_bound {I : Type*} (G B : Finset I) (p : I→ℝ)
    {q a C D t : ℝ} (hq : 0<q) (hq₁ : q<1)
    (ha : 0≤a) (hC : 0≤C) (hD : 0≤D) (ht : 0≤t)
    (hPG : ∀ i∈G,0≤p i) (hPB : ∀ i∈B,0≤p i)
    (hG : (G.card:ℝ)≤C*a*Real.exp (-t)) (hB : (B.card:ℝ)≤D*a)
    (hMassG : ∑ i∈G,p i≤1) (hMassB : ∑ i∈B,p i≤Real.exp (-t)) :
    (∑ i∈G,p i^q)+(∑ i∈B,p i^q)≤
      (C^(1-q)+D^(1-q))*a^(1-q)*Real.exp (-(min q (1-q))*t) := by
  have hPow : 0≤1-q := sub_nonneg.mpr hq₁.le
  have h₁ := subunit_group_mass_bound G p hq hq₁ hPG
  have h₂ := subunit_group_mass_bound B p hq hq₁ hPB
  have h₃ := mul_le_mul
    (Real.rpow_le_rpow (Nat.cast_nonneg G.card) hG hPow)
    (Real.rpow_le_rpow (Finset.sum_nonneg hPG) hMassG hq.le)
    (Real.rpow_nonneg (Finset.sum_nonneg hPG) _) (Real.rpow_nonneg (mul_nonneg (mul_nonneg hC ha) (Real.exp_pos _).le) _)
  have h₄ := mul_le_mul
    (Real.rpow_le_rpow (Nat.cast_nonneg B.card) hB hPow)
    (Real.rpow_le_rpow (Finset.sum_nonneg hPB) hMassB hq.le)
    (Real.rpow_nonneg (Finset.sum_nonneg hPB) _) (Real.rpow_nonneg (mul_nonneg hD ha) _)
  rw [Real.mul_rpow (mul_nonneg hC ha) (Real.exp_pos _).le,
    Real.mul_rpow hC ha,Real.one_rpow,mul_one,←Real.exp_mul] at h₃
  rw [Real.mul_rpow hD ha,←Real.exp_mul] at h₄
  have h₅ : Real.exp ((-t)*(1-q))≤Real.exp (-(min q (1-q))*t) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_right q (1-q)) ht])
  have h₆ : Real.exp ((-t)*q)≤Real.exp (-(min q (1-q))*t) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_left q (1-q)) ht])
  have H := add_le_add (h₁.trans (h₃.trans (mul_le_mul_of_nonneg_left h₅
    (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg ha _)))))
    (h₂.trans (h₄.trans (mul_le_mul_of_nonneg_left h₆
    (mul_nonneg (Real.rpow_nonneg hD _) (Real.rpow_nonneg ha _)))))
  exact H.trans_eq (by ring)

theorem actual_subunit_entropy_from_negative_tests (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hB : ∀ᵐ x ∂ν,‖x‖≤R)
    (ξ : ℕ→V) (w : ℕ→ℂ) (hw : ∀ j,‖w j‖=1) (hL : ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖) (hFirst : 4≤‖ξ 0‖)
    {Q b q : ℝ} (hQ : 1<Q) (hU : ∀ j,‖ξ (j+1)‖≤Q*‖ξ j‖)
    (hb : 0≤b) (hb₁ : b≤1) (hq : 0<q) (hq₁ : q<1)
    (hMoment : ∀ n : ℕ,
      (∫ x,phaseTest (phaseMode ξ (fun j : Fin n=>w j)) (-b/8) x ∂ν)≤(1-b^2/16)^n) :
    ∃ C : ℝ,∀ᶠ r : ℝ in 𝓝[>] 0,
      meshRenyi ν R r q≤
        ((finrank ℝ V:ℝ)-(min q (1-q))*b^2/(64*(1-q)*Real.log Q))*Real.log r⁻¹+C := by
  classical
  obtain ⟨c,hc,D,HB⟩ := good_bad_cells_uniform_phase_bounds ν hR hB
  let C₁ := Real.exp (2*D)/c
  let C₂ := volume.real (closedBall (0:V) (R+2*distConstant V))
  have hC₁ : 0<C₁ := div_pos (Real.exp_pos _) hc
  have hC₂ : 0≤C₂ := measureReal_nonneg
  let A := C₁^(1-q)+C₂^(1-q)
  have hA : 0<A := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_nonneg hC₂ _)
  have hf : 0<‖ξ 0‖ := (by norm_num : (0:ℝ)<4).trans_le hFirst
  have hQ' : 0<Real.log Q := Real.log_pos hQ
  have hq' : 0<1-q := sub_pos.mpr hq₁
  let K := (min q (1-q))*b^2/(64*(1-q)*Real.log Q)
  refine ⟨Real.log A/(1-q)+K*Real.log ‖ξ 0‖,?_⟩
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
  let B := badCells ν R r Y b
  let p (z : Addr V) := ν.real (mesh r z)
  let t := (n:ℝ)*b^2/64
  let a := (r^finrank ℝ V)⁻¹
  have ha : 0<a := inv_pos.mpr (pow_pos hr₀ _)
  have ht : 0≤t := by unfold t; positivity
  obtain ⟨hG,hBad⟩ := HB ξ (fun j : Fin n=>w j) (fun j=>hw j) hL hFirst hr₀ hr₁ hb hb₁ hFreq (hMoment n)
  have hG' : (G.card:ℝ)≤C₁*a*Real.exp (-t) := by
    have H := (le_div_iff₀ (mul_pos hc (pow_pos hr₀ _))).mpr hG
    refine H.trans_eq ?_
    rw [Real.exp_sub]
    unfold C₁ a t
    rw [Real.exp_neg]
    ring
  have hSubG : G⊆occupied ν R r := Finset.filter_subset _ _
  have hSubB : B⊆occupied ν R r := Finset.sdiff_subset
  have hB' : (B.card:ℝ)≤C₂*a := by
    have H := (le_div_iff₀ (pow_pos hr₀ _)).mpr (occupied_card_volume ν hr₀ hr₁ hB)
    exact (Nat.cast_le.mpr (Finset.card_le_card hSubB)).trans H
  have hMG : ∑ z∈G,p z≤1 := by
    rw [←occupied_probability_sum ν hr₀ hB]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSubG (fun _ _ _=>measureReal_nonneg)
  have hBT : (∑ z∈B,p z)≤Real.exp (-t) := by
    convert hBad using 2
    unfold t
    ring
  have hCap := two_group_power_bound G B p hq hq₁ ha.le hC₁.le hC₂ ht
    (fun _ _=>measureReal_nonneg) (fun _ _=>measureReal_nonneg) hG' hB' hMG hBT
  have hS : (∑ z∈G,p z^q)+(∑ z∈B,p z^q)=∑ z∈occupied ν R r,p z^q := by
    change (∑ z∈G,p z^q)+(∑ z∈occupied ν R r\G,p z^q)=_
    rw [add_comm,Finset.sum_sdiff hSubG]
  rw [hS] at hCap
  have Hlog := Real.log_le_log
    (positive_power_mass _ p q (fun _ hz=>occupied_positive ν hz) (occupied_probability_sum ν hr₀ hB)) hCap
  change Real.log _≤Real.log (A*a^(1-q)*Real.exp (-(min q (1-q))*t)) at Hlog
  rw [Real.log_mul (mul_pos hA (Real.rpow_pos_of_pos ha _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hA.ne' (Real.rpow_pos_of_pos ha _).ne',Real.log_exp,Real.log_rpow ha] at Hlog
  have haL : Real.log a=(finrank ℝ V:ℝ)*Real.log r⁻¹ := by unfold a; rw [Real.log_inv,Real.log_pow,Real.log_inv]; ring
  rw [haL] at Hlog
  change -Real.log (∑ z∈occupied ν R r,p z^q)/(q-1)≤_
  rw [show -Real.log (∑ z∈occupied ν R r,p z^q)/(q-1)=Real.log (∑ z∈occupied ν R r,p z^q)/(1-q) by
    rw [show 1-q=-(q-1) by ring,div_neg,neg_div]]
  apply (div_le_iff₀ hq').mpr
  rw [Real.log_div (inv_pos.mpr hr₀).ne' hf.ne'] at hN
  have hNN := mul_le_mul_of_nonneg_right hN (show 0≤(min q (1-q))*b^2/64 by positivity)
  have e : ((Real.log r⁻¹-Real.log ‖ξ 0‖)/Real.log Q)*((min q (1-q))*b^2/64) =
      (1-q)*K*(Real.log r⁻¹-Real.log ‖ξ 0‖) := by unfold K; field_simp [hq'.ne',hQ'.ne']
  rw [e] at hNN
  have he₀ : Real.log A/(1-q)*(1-q)=Real.log A := div_mul_cancel₀ _ hq'.ne'
  unfold t at Hlog
  nlinarith only [Hlog,hNN,he₀]

#print axioms actual_subunit_entropy_from_negative_tests
end PeakFlat.SubunitCellEntropyFromTests
