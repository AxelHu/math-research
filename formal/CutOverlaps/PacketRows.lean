import CutOverlaps.PacketResidue

/-! A fine row uses exactly the original conditional probabilities,
with repeated values retained. The identity holds for vector means. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory
variable {E L : Type*} (p : Law E) (f : E → L) (i : Fin p.size)

def row := {j | f (p.value j) = f (p.value i)}

theorem row_mass : p.mass.real (row p f i) = Cell.size p f (p.value i) := by
  rw [←integral_indicator_one (Set.to_countable _).measurableSet,p.integrate]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : f (p.value j) = f (p.value i) <;> simp [row,Set.indicator,Cell.part,h]

theorem row_live : 0 < p.mass.real (row p f i) := by
  rw [row_mass]
  exact Cell.positive p f i

def rowLaw := Kernel.sample p.mass (row p f i)

theorem row_known (j : Fin (rowLaw p f i).size) :
    f (p.value ((rowLaw p f i).value j)) = f (p.value i) :=
  Kernel.supported p.mass (row p f i) (row_live p f i) j

theorem row_fraction (a : Fin p.size) :
    ∑ j ∈ univ.filter (fun j => (rowLaw p f i).value j = a), (rowLaw p f i).weight j =
      Cell.fraction p f (p.value i) a := by
  set q := rowLaw p f i
  have h : q.mass.real {j | q.value j = a} = Narrow.weight p.mass (row p f i) a /
      p.mass.real (row p f i) := sample_law p.mass _ (row_live p f i) a
  rw [Narrow.restricted,row_mass] at h
  rw [←integral_indicator_one (Set.to_countable _).measurableSet,q.integrate] at h
  rw [sum_filter]
  simp only [Set.indicator,Set.mem_setOf_eq,Pi.one_apply,mul_ite,mul_one,mul_zero] at h
  exact h

theorem row_mean {V : Type*} [AddCommMonoid V] [Module ℝ V] (Y : E → V) :
    ∑ j, (rowLaw p f i).weight j • Y (p.value ((rowLaw p f i).value j)) =
      ∑ a, Cell.fraction p f (p.value i) a • Y (p.value a) := by
  let q := rowLaw p f i
  have maps (j) (_ : j ∈ univ) : q.value j ∈ univ := mem_univ _
  rw [←sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun a _ => ?_
  rw [←row_fraction p f i a,Finset.sum_smul]
  refine sum_congr rfl fun j hj => ?_
  rw [show (rowLaw p f i).value j = a from (mem_filter.mp hj).2]

end CutOverlaps.Dictionary.Packet
