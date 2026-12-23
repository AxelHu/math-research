import CutOverlaps.PacketGainRowFuture
import CutOverlaps.SharedReading

/-! Exact chain rule for the actual packet filtration, including
the conditional information of an arbitrary future observation. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν]

theorem fresh_info {X Y : Cells (Path A)} (fx : Ahead X) (fy : Ahead Y) (n : ℕ) :
    cmi (independent ν) (Grid.moved X n) (Grid.moved Y n) (words A n) =
      cmi (independent ν) X Y (blank _) := by
  let μ := independent ν
  let R := words A n
  let U := Grid.moved X n
  let V := Grid.moved Y n
  have u : cmi μ U R (blank _) = 0 := (cmi_symm μ U R _).trans (fresh ν fx n).zero
  have all : cmi μ R (V.pair U) (blank _) = 0 := (fresh ν (fy.pair fx) n).zero
  rw [cmi_chain,pair_unit,(fresh ν fy n).zero,zero_add,cmi_symm] at all
  have both := cmi_chain μ U R V (blank _)
  rw [pair_unit,u,zero_add,Cells.pair_comm R,cmi_chain,pair_unit,all,add_zero] at both
  refine both.symm.trans ?_
  rw [cmi,cmi,pair_unit,pair_unit]
  have blank' : Grid.moved (blank (Path A)) n = blank _ := by
    apply Cells.ext
    intro x
    ext y
    change shift n y ∈ (blank _).atPoint (shift n x) ↔ _
    rw [blank_at,blank_at]
    exact Iff.rfl
  have a : entropy μ univ U (blank _) = entropy μ univ X (blank _) := by
    rw [← blank']
    exact pull_entropy (shift_preserving (bernoulli ν) n) _ _
  exact congrArg₂ (· - ·) a (pull_entropy (shift_preserving (bernoulli ν) n) _ _)

def rowGain (Z : Cells (Path A)) (m : ℕ) :=
  cmi (independent ν) Z (words A m) (blank _)

omit [IsProbabilityMeasure ν] in
theorem row_zero (Z : Cells (Path A)) : rowGain ν Z 0 = 0 := by
  have e : words A 0 = blank _ := by
    apply Cells.ext
    intro x
    rw [blank_at]
    exact eq_univ_of_forall fun _ => funext fun i : Fin 0 => Fin.elim0 i
  simp only [rowGain,e,cmi,pair_unit,sub_self]

theorem row_add (Z : Cells (Path A)) (n m : ℕ) :
    rowGain ν Z (n+m) = rowGain ν Z n +
      cmi (independent ν) (Grid.moved (words A m) n) Z (words A n) := by
  rw [rowGain,rowGain,Chunk.join_words,cmi_chain,pair_unit,cmi_symm _ Z (Grid.moved _ _)]

end DistinctPressure.PacketGain
