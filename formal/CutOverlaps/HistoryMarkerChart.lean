import CutOverlaps.LineLinearizer
import DistinctPressure.DirectGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Real analytic charts on the whole interval, including both
endpoints. The inverse on a neighborhood is a single function. -/

noncomputable section
open Set Filter Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers
open Line
local notation "seg" => Line.segment

variable {A : Type*} {f : A → ℝ → ℝ}

variable {u : ℝ → ℝ}

theorem inj (hol : AnalyticOnNhd ℝ u seg)
    (reg : ∀ x ∈ seg, deriv u x ≠ 0) : InjOn u seg := by
  have ne {x y : ℝ} (hx : x ∈ seg) (hy : y ∈ seg) (lt : x < y) :
      u x ≠ u y := by
    intro eq
    have sub : Icc x y ⊆ seg := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z,hz,zero⟩ := exists_deriv_eq_zero lt (hol.continuousOn.mono sub) eq
    exact reg z (sub (Ioo_subset_Icc_self hz)) zero
  intro x hx y hy eq
  exact le_antisymm (le_of_not_gt fun gt => ne hy hx gt eq.symm)
    (le_of_not_gt fun gt => ne hx hy gt eq)

theorem chart (hol : AnalyticOnNhd ℝ u seg)
    (reg : ∀ x ∈ seg, deriv u x ≠ 0) :
    ∃ c : MarkerChart seg, c.C = u := by
  have localInj (x : ℝ) (hx : x ∈ seg) : ∃ t ∈ 𝓝 x, InjOn u t := by
    have e := (hol _ hx).hasStrictDerivAt.eventually_left_inverse (reg _ hx)
    let r := (hol _ hx).hasStrictDerivAt.localInverse _ _ _ (reg _ hx)
    refine ⟨{y | r (u y) = y},e,?_⟩
    exact (show LeftInvOn r u _ from fun _ h => h).injOn
  obtain ⟨t,nt,one⟩ := (inj hol reg).exists_mem_nhdsSet isCompact_Icc
    (fun x hx => (hol x hx).continuousAt) localInj
  let L := Function.invFunOn u t
  have left (x : ℝ) (hx : x ∈ seg) : L ∘ u =ᶠ[𝓝 x] id :=
    mem_of_superset (mem_nhdsSet_iff_forall.mp nt x hx)
      (fun _ h => one.leftInvOn_invFunOn h)
  refine ⟨⟨u,L,hol,?_,left⟩,rfl⟩
  intro x hx
  apply (analyticAt_comp_iff_of_deriv_ne_zero (hol _ hx) (reg _ hx)).mp
  exact analyticAt_id.congr (left x hx).symm

theorem letters (sys : Interval f) :
    ∃ c : A → MarkerChart seg, ∀ i, (c i).C = f i := by
  choose c eq using fun i => chart (sys.analytic i) (fun x hx => abs_pos.mp (sys.slope i x hx).1)
  exact ⟨c,eq⟩

end CutOverlaps.History.Markers
