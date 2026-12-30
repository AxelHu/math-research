module

public import PriceFiber.Separate

/-! A balanced table splits into balanced pieces of given joint weight. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {I G H C ι : Type*} [AddCommMonoid I] [AddCommGroup G] [AddCommGroup H]
variable [Fintype C] {n : ℕ}
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p


open scoped Classical

namespace Products

theorem split [DecidableEq C] [DecidableEq K] (A : Products O G I) (L : ι → G →+ H)
    (tag : I → Tags C K) (U : C → K → H →+ H)
    (eig : ∀ i z, A.holds i z → ∀ j c b,
      push O (U c b) (push O (L j) z) = χ (tag i c b) • push O (L j) z)
    {x : Table O G} (h : x ∈ A.span n) (hb : ∀ j, push O (L j) x = 0) :
    ∃ w : Tags C K → Table O G, (∑ t, w t) = x ∧
      ∀ t, w t ∈ A.part tag n t ∧ ∀ j, push O (L j) (w t) = 0 := by
  classical
  obtain ⟨w,rfl,hw⟩ := A.collect tag h
  refine ⟨w,rfl,fun t => ⟨hw t,fun j => ?_⟩⟩
  refine separate U (fun t => push O (L j) (w t)) univ t (mem_univ _) ?_ ?_
  · intro v c b
    refine A.by_part tag (P := fun y =>
        push O (U c b) (push O (L j) y) = χ (v c b) • push O (L j) y)
      ?_ (by simp) ?_ ?_ (hw v)
    · intro i _ he z hz
      rw [← he]
      exact eig i z hz j c b
    · intro x y hx hy
      rw [map_add,map_add,hx,hy,smul_add]
    · intro a y hy
      rw [push_scale,push_scale,hy,smul_comm]
  · rw [← map_sum]
    exact hb j

end Products

end PhasePrices.Fiber
