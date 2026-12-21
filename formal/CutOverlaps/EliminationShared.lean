import CutOverlaps.EliminationValues

/-! Removing a common factor preserves the new relation
on the whole open domain. On a region where the new relation
failed, that factor would vanish at infinitely many values
of the single shared coordinate. -/

noncomputable section
open MvPolynomial Set Topology Filter
namespace CutOverlaps.Elimination

variable {p q h : Poly} {j : Fin 3} {w : ℂ → Fin 3 → ℂ} {U : Set ℂ}

theorem zero_of_shared (single_var : ∀ i, i ≠ j → degreeOf i h ≤ 0)
    (inj : InjOn (fun z => w z j) U) (large : U.Infinite)
    (zero : ∀ z ∈ U, eval (w z) h = 0) : h = 0 := by
  let S := (fun z => w z j) '' U
  have big : S.Infinite := (Set.infinite_image_iff inj).mpr large
  apply MvPolynomial.funext_set (fun _ => S) (fun _ => big)
  intro x hx
  obtain ⟨z,hz,eq⟩ := hx j (mem_univ _)
  rw [map_zero,←single (p := h) (u := w z) (v := x) single_var eq,zero z hz]

theorem remove (nonzero : h ≠ 0) (single_var : ∀ i, i ≠ j → degreeOf i h ≤ 0)
    (op : IsOpen U) (cont : ∀ i, ContinuousOn (fun z => w z i) U)
    (inj : InjOn (fun z => w z j) U)
    (eq : ∀ z ∈ U, eval (w z) (h*p) = 0) :
    ∀ z ∈ U, eval (w z) p = 0 := by
  intro z hz
  by_contra ne
  let S := {x | x ∈ U ∧ eval (w x) p ≠ 0}
  have nh : S ∈ 𝓝 z := by
    have at_z := (continuous p cont).continuousAt (op.mem_nhds hz)
    exact inter_mem (op.mem_nhds hz) (at_z.eventually_ne ne)
  apply nonzero
  refine zero_of_shared single_var (inj.mono (fun _ hx => hx.1 : S ⊆ U))
    (infinite_of_mem_nhds z nh) ?_
  intro x hx
  have vanish := eq x hx.1
  rw [map_mul] at vanish
  exact (mul_eq_zero.mp vanish).resolve_right hx.2

def Shared (p q : Poly) (j : Fin 3) : Prop :=
  ∀ h : Poly, h ∣ p → h ∣ q → ∀ i, i ≠ j → degreeOf i h ≤ 0

end CutOverlaps.Elimination
