import CutOverlaps.ClockPacketSample

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components
open scoped Classical

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c : X → ℤ)

def ratio (b : ℤ) (x : X) := μ.real {y | c y = c x + b} / μ.real {y | c y = c x}

theorem ratio_cost (b : ℤ) : (∫ x, ratio μ c b x ∂μ) ≤ 1 := by
  let U := Dictionary.label c
  let key (V : Set X) := if h : V.Nonempty then c h.choose else 0
  have read (V) (hV : V ∈ U.parts) (x) (hx : x ∈ V) : c x = key V := by
    have live : V.Nonempty := ⟨x,hx⟩
    rw [show key V = c live.choose from dif_pos live]
    change x ∈ U.atPoint live.choose
    rwa [U.eq_of_mem hV live.choose_spec]
  let E (V) := {y | c y = key V + b}
  have dis : (↑U.parts : Set (Set X)).PairwiseDisjoint E := by
    intro V hV W hW ne
    apply Set.disjoint_left.mpr
    intro z hv hw
    have eq := add_right_cancel (show key V + b = key W + b from
      (show c z = key V + b from hv).symm.trans hw)
    obtain ⟨x,ex⟩ := U.represented hV
    obtain ⟨y,ey⟩ := U.represented hW
    have same : x ∈ U.atPoint y :=
      (read V hV x (ex ▸ U.mem x)).trans (eq.trans (read W hW y (ey ▸ U.mem y)).symm)
    exact ne (ex.symm.trans ((U.stable same).trans ey))
  have cap : ∑ V ∈ U.parts, μ.real (E V) ≤ 1 := by
    rw [←measureReal_biUnion_finset dis (fun _ _ => (Set.to_countable _).measurableSet)]
    exact measureReal_le_one
  rw [←setIntegral_univ,U.integral_sum μ MeasurableSet.univ Integrable.of_finite]
  refine le_trans (Finset.sum_le_sum fun V hV => ?_) cap
  have eq : Set.EqOn (ratio μ c b) (fun _ => μ.real (E V) / μ.real V) V := by
    intro x hx
    have h : {y | c y = c x} = V := U.eq_of_mem hV hx
    rw [ratio,h,read V hV x hx]
  rw [univ_inter,setIntegral_congr_fun (U.part_meas hV) eq,setIntegral_const,smul_eq_mul]
  rcases (measureReal_nonneg (μ := μ) (s := V)).eq_or_lt with h|h
  · rw [←h,zero_mul]
    exact measureReal_nonneg
  rw [mul_div_cancel₀ _ h.ne']

theorem cost_three :
    (∫ x, ratio μ c (-1) x + ratio μ c 0 x + ratio μ c 1 x ∂μ) ≤ 3 := by
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite]
  linarith only [ratio_cost μ c (-1),ratio_cost μ c 0,ratio_cost μ c 1]

end DistinctPressure.PacketGain.Clock
