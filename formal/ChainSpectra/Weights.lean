import ChainSpectra.Perfect
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Signed or vector-valued weights may cancel. Finitely many zero
weights are allowed. -/

noncomputable section
open Set Filter Topology
namespace ChainSpectra

variable {I E : Type*} [NormedAddCommGroup E] {K : Set (Set I)}
  {w : I → E} {s : Set I}

def mass (w : I → E) (s : Set I) := ∑' i, s.indicator w i

theorem coord_continuous (w : I → E) (i : I) :
    Continuous (fun s : Set I => s.indicator w i) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [agrees_nhds s (finite_singleton i)] with t ht
  by_cases hi : i ∈ s
  · exact (indicator_of_mem ((ht i rfl).mp hi) w).trans (indicator_of_mem hi w).symm
  · exact (indicator_of_notMem (fun h => hi ((ht i rfl).mpr h)) w).trans
      (indicator_of_notMem hi w).symm

variable [CompleteSpace E]

theorem mass_continuous (hw : Summable (fun i => ‖w i‖)) :
    Continuous (mass w) := by
  refine continuous_tsum (coord_continuous w) hw ?_
  intro i s
  by_cases hi : i ∈ s
  · rw [indicator_of_mem hi]
  · rw [indicator_of_notMem hi,norm_zero]
    exact norm_nonneg _

theorem mass_insert (hw : Summable w) {i : I} (hi : i ∉ s) :
    mass w (insert i s) = w i + mass w s := by
  have h : Disjoint ({i} : Set I) s := disjoint_singleton_left.mpr hi
  have hx : ∑' j, ({i} : Set I).indicator w j = w i := by
    rw [tsum_eq_single i,indicator_of_mem (mem_singleton _)]
    exact fun j hn => indicator_of_notMem (show j ∉ ({i} : Set I) from hn) w
  rw [mass, ← singleton_union, indicator_union_of_disjoint h,
    (hw.indicator _).tsum_add (hw.indicator _),hx,mass]

theorem invisible_mass (hw : Summable w) :
    invisible K (mass w) s = {i ∈ extensions K s | w i = 0} := by
  ext i
  constructor
  · rintro ⟨hi,h⟩
    have hx := h s Subset.rfl rfl
    rw [mass_insert hw hi.1] at hx
    exact ⟨hi,add_right_cancel (hx.trans (zero_add _).symm)⟩
  · rintro ⟨hi,hz⟩
    refine ⟨hi,fun t ht he => ?_⟩
    rw [mass_insert hw (show i ∉ t from fun h => hi.1 (ht h)),hz,zero_add,he]

end ChainSpectra
