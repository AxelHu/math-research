import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The support of growth of a continuous cumulative path, including its two possible endpoints. -/

noncomputable section
open Set Filter
open scoped Classical

namespace ReflectedPins


def clock := Icc (0:ℝ) 1

/-- Support defined by positive increments in every relative neighborhood.
No measure on the parameter interval needs to be chosen. -/
def active (M : ℝ → ℝ) : Set ℝ :=
  {u | u ∈ clock ∧ ∀ a b : ℝ, a < u → u < b → M (max 0 a) < M (min 1 b)}

theorem active_closed (M : ℝ → ℝ) : IsClosed (active M) := by
  have h : active M = clock ∩
      ⋂ a : ℝ, ⋂ b : ℝ, ⋂ (_ : M (min 1 b) ≤ M (max 0 a)), (Ioo a b)ᶜ := by
    ext u
    simp only [mem_inter_iff,mem_iInter,mem_compl_iff,mem_Ioo]
    exact ⟨fun hu => ⟨hu.1,fun a b hab hw => (hu.2 a b hw.1 hw.2).not_ge hab⟩,
      fun hu => ⟨hu.1,fun a b ha hb => lt_of_not_ge fun h => hu.2 a b h ⟨ha,hb⟩⟩⟩
  rw [h]
  exact isClosed_Icc.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isOpen_Ioo.isClosed_compl)

theorem active_compact (M : ℝ → ℝ) : IsCompact (active M) :=
  isCompact_Icc.of_isClosed_subset (active_closed M) fun _ h => h.1

structure Counter (M : ℝ → ℝ) : Prop where
  zero : M 0 = 0
  cont : ContinuousOn M clock
  mono : MonotoneOn M clock
  unit : ∀ v ∈ clock, ∀ u ∈ clock, v ≤ u → M u-M v ≤ u-v
  stop : M (1/2) = M 1

namespace Counter

variable {M : ℝ → ℝ} (C : Counter M)
include C

theorem half {u : ℝ} (h : u ∈ active M) : u ≤ 1/2 := by
  by_contra! he
  have hm := h.2 (1/2) 2 he (by linarith only [h.1.2])
  norm_num at hm
  exact hm.ne C.stop

theorem inside {x y : ℝ} (hx : x ∈ clock) (hy : y ∈ clock) (hxy : x ≤ y)
    (h : M x < M y) : ∃ u ∈ active M, x < u ∧ u < y := by
  let c := (M x+M y)/2
  have hx' : M x < c := by unfold c;linarith
  have hy' : c < M y := by unfold c;linarith
  have hc := C.cont.mono (Icc_subset_Icc hx.1 hy.2)
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hxy hc
    (show c ∈ Icc (M x) (M y) from ⟨hx'.le,hy'.le⟩)
  let K := {w | w ∈ Icc x y ∧ M w = c}
  have hk : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hc continuousOn_const)
      (fun _ hw => hw.1)
  obtain ⟨u,hu,hmax⟩ := hk.exists_isGreatest ⟨z,hz,hz'⟩
  have huo : u ∈ clock := Icc_subset_Icc hx.1 hy.2 hu.1
  have hlu : x < u := lt_of_le_of_ne hu.1.1 (by
    intro e
    exact hx'.ne ((congrArg M e).trans hu.2))
  have hru : u < y := lt_of_le_of_ne hu.1.2 (by
    intro e
    exact hy'.ne (hu.2.symm.trans (congrArg M e)))
  refine ⟨u,⟨huo,?_⟩,hlu,hru⟩
  intro a b ha hb
  have ha' := max_le huo.1 ha.le
  have hb' := le_min huo.2 hb.le
  have hm := C.mono ⟨le_max_left _ _,ha'.trans huo.2⟩ huo ha'
  have hn := C.mono huo ⟨huo.1.trans hb',min_le_left _ _⟩ hb'
  apply hm.trans_lt
  apply lt_of_le_of_ne hn
  intro h'
  let v := min y b
  have huv : u < v := lt_min hru hb
  have hv : v ∈ Icc x y := ⟨hlu.le.trans huv.le,min_le_left _ _⟩
  have hv' : v ∈ clock := Icc_subset_Icc hx.1 hy.2 hv
  have hm' := C.mono huo hv' huv.le
  have hn' := C.mono hv' ⟨huo.1.trans hb',min_le_left _ _⟩ (min_le_min hy.2 le_rfl)
  exact huv.not_ge (hmax (show v ∈ K from ⟨hv,by linarith only [hu.2,h',hm',hn']⟩))

end Counter

end ReflectedPins
