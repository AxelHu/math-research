import CutOverlaps.HistoryScanDefect
import CutOverlaps.StepPlaneProbe
import CutOverlaps.ClockPacketTerminal

/-! Terminal potential in a translated grid. Count the
neighbours as a set of shifts so the estimate remains a
joint entropy bound in the two-dimensional case. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components

open Step.Plane
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c f : X → GridPoint)

def ratio (b : GridPoint) (x : X) := μ.real {y | c y = c x + b} / μ.real {y | c y = c x}

theorem ratio_cost (b : GridPoint) : (∫ x, ratio μ c b x ∂μ) ≤ 1 := by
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


def near : Finset GridPoint := (Finset.Icc (-1) 1) ×ˢ (Finset.Icc (-1) 1)

theorem cost_nine :
    (∫ x, ∑ b ∈ near, ratio μ c b x ∂μ) ≤ 9 := by
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  refine (Finset.sum_le_sum fun b _ => ratio_cost μ c b).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,near,Finset.card_product,Int.card_Icc]
  norm_num [show (3:ℤ).toNat = 3 by rfl,Int.toNat]

theorem box_nine {x : X} {i j d : ℕ}
    (close : ∀ y ∈ box f d d ((f x).1+i,(f x).2+j), c y - c x ∈ near)
    (live : 0 < μ.real ((Dictionary.label f).atPoint x))
    (active : 0 < μ.real ((Dictionary.label c).atPoint x))
    (hi : i < d) (hj : j < d) :
    Real.log (Step.Plane.mass μ f d d ((f x).1+i,(f x).2+j)) - Real.log (μ.real {y | c y = c x}) ≤
      ∑ b ∈ near, ratio μ c b x := by
  let E (b : GridPoint) := {y | c y = c x + b}
  have p : 0 < μ.real {y | c y = c x} := active
  have cap : Step.Plane.mass μ f d d ((f x).1+i,(f x).2+j) ≤ ∑ b ∈ near, μ.real (E b) := by
    have incl : box f d d ((f x).1+i,(f x).2+j) ⊆ ⋃ b ∈ near, E b := by
      intro y hy
      exact mem_iUnion₂.mpr ⟨_,close y hy,(add_sub_cancel _ _).symm⟩
    exact (measureReal_mono incl (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
  have pos := mass_live μ f hi hj live
  rw [← Real.log_div pos.ne' p.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos pos p)).trans ((sub_le_self _ zero_le_one).trans ?_)
  unfold ratio
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right cap p.le

end CutOverlaps.History.Sets.Scan
