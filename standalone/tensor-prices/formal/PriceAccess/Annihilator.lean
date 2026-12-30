module

public import OrderedPhases.Tensor
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Testing a full word by separate factors of an annihilator character. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Access

open OrderedPhases OrderedPhases.Power

variable {p : ℕ} [Fact p.Prime]
  {X D J : Type} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup D] [Module (ZMod p) D]

/-- No assumption on the dimension or codimension of the code. -/
theorem membership (C : Submodule (ZMod p) D)
    [Fintype C.dualAnnihilator] [DecidablePred (· ∈ C)] (y : D) :
    (∑ z : C.dualAnnihilator, ZMod.stdAddChar (z.val y)) =
      if y ∈ C then (Fintype.card C.dualAnnihilator : ℂ) else 0 := by
  split
  · next hy =>
    have hz (z : C.dualAnnihilator) : z.val y = 0 :=
      (Submodule.mem_dualAnnihilator _).mp z.property y hy
    simp [hz]
  · next hy =>
    obtain ⟨f,hf,hC⟩ := Submodule.exists_le_ker_of_notMem hy
    let d : C.dualAnnihilator := ⟨f,(Submodule.mem_dualAnnihilator _).mpr
      fun _ hw => LinearMap.mem_ker.mp (hC hw)⟩
    let g (z : C.dualAnnihilator) := ZMod.stdAddChar (z.val y)
    have hne : ZMod.stdAddChar (f y) ≠ 1 := by
      intro he
      exact hf (ZMod.injective_stdAddChar (he.trans ZMod.stdAddChar.map_zero_eq_one.symm))
    have h : ZMod.stdAddChar (f y) * (∑ z, g z) = 1 * ∑ z, g z := by
      rw [one_mul,Finset.mul_sum]
      apply Fintype.sum_equiv (Equiv.addLeft d)
      intro z
      exact (ZMod.stdAddChar.map_add_eq_mul (f y) (z.val y)).symm
    exact (mul_eq_mul_right_iff.mp h).resolve_left hne

theorem factors [Fintype J] [DecidableEq J]
    (z : Module.Dual (ZMod p) (J → D)) (y : J → D) :
    ZMod.stdAddChar (z y) =
      ∏ j, ZMod.stdAddChar (z (Pi.single j (y j))) := by
  have hs : ∑ j, Pi.single j (y j) = y := by
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.single_apply,Fintype.sum_ite_eq]
  have ha (s : Finset J) :
      ZMod.stdAddChar (z (∑ j ∈ s, Pi.single j (y j))) =
        ∏ j ∈ s, ZMod.stdAddChar (z (Pi.single j (y j))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,map_add,
        AddChar.map_add_eq_mul,ih]
  simpa only [hs] using ha Finset.univ

/-- The common character is chosen once, before averaging over words. -/
theorem program [Fintype D] [Fintype X] (U : X →ₗ[ZMod p] D)
    (hi : Function.Injective U) [Fintype (LinearMap.range U).dualAnnihilator] (f : D → ℂ) :
    (Fintype.card (LinearMap.range U).dualAnnihilator : ℂ) * ∑ x, f (U x) =
      ∑ z : (LinearMap.range U).dualAnnihilator,
        ∑ y, ZMod.stdAddChar (z.val y) * f y := by
  classical
  let C := LinearMap.range U
  let N : ℂ := Fintype.card (LinearMap.range U).dualAnnihilator
  have he (y : D) :
      (∑ x, if y = U x then N * f y else 0) =
        (∑ z : C.dualAnnihilator, ZMod.stdAddChar (z.val y)) * f y := by
    rw [membership]
    split
    · next hy =>
      obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hy
      simp only [hi.eq_iff,Fintype.sum_ite_eq,N]
    · next hy =>
      have hn (x) : y ≠ U x := fun h => hy ⟨x,h.symm⟩
      simp [hn]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (z : C.dualAnnihilator) y => ZMod.stdAddChar (z.val y) * f y)]
  simp_rw [← Finset.sum_mul,← he]
  rw [Finset.sum_comm]
  simp [N,Finset.mul_sum]


end PhasePrices.Access
