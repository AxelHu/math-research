module
public import PriceChain.Regular
public import PriceChain.Discriminant

@[expose] public section

/-!
# Removing the radical of an entire series

Projection preserves all coefficients. The reduced series separates
vectors already in degree zero. Equivalences descend through any
pair of such projections, including after adjoining a regular chain.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X Y U V : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {A : Series K X} {B : Series K Y} {C : Series K U} {D : Series K V}

structure Reduction (A : Series K X) (C : Series K U) where
  proj : X →ₗ[K] U
  lift : U →ₗ[K] X
  section_eq : ∀ u, proj (lift u) = u
  pairing : ∀ j x y, C j (proj x) (proj y) = A j x y
  sep : ∀ u, (∀ v, C 0 u v = 0) → u = 0

lemma Reduction.adjoin (h : Reduction A C) {M : Series K E} {P : End K E} {n : ℕ}
    (r : Regular M P n) : Nonempty (Reduction (join M A) (join M C)) := by
  refine ⟨⟨LinearMap.id.prodMap h.proj,LinearMap.id.prodMap h.lift,?_,?_,?_⟩⟩
  · intro u
    exact Prod.ext rfl (h.section_eq u.2)
  · intro j x y
    exact congrArg (M j x.1 y.1 + ·) (h.pairing j x.2 y.2)
  intro x hx
  refine Prod.ext (r.sep _ fun v => ?_) (h.sep _ fun v => ?_)
  · simpa [join] using hx (v,0)
  simpa [join] using hx (0,v)

lemma Reduction.inject (h : Reduction A C) (g : Reduction B D) (he : Equivalent A B) :
    ∃ T : U →ₗ[K] V, Function.Injective T ∧ ∀ j x y, D j (T x) (T y) = C j x y := by
  obtain ⟨e,he'⟩ := he
  let T := g.proj.comp (e.toLinearMap.comp h.lift)
  have ht (j x y) : D j (T x) (T y) = C j x y := by
    change D j (g.proj (e (h.lift x))) (g.proj (e (h.lift y))) = _
    rw [g.pairing,he',← h.pairing,h.section_eq,h.section_eq]
  refine ⟨T,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),ht⟩
  intro x hx
  apply h.sep
  intro y
  rw [← ht,hx,map_zero]
  rfl

theorem Reduction.transport [FiniteDimensional K U] [FiniteDimensional K V]
    (h : Reduction A C) (g : Reduction B D) (he : Equivalent A B) : Equivalent C D := by
  obtain ⟨T,ht,hh⟩ := h.inject g he
  obtain ⟨S,hs,_⟩ := g.inject h he.symm
  have hd := le_antisymm (LinearMap.finrank_le_finrank_of_injective ht)
    (LinearMap.finrank_le_finrank_of_injective hs)
  exact ⟨LinearEquiv.ofBijective T ⟨ht,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp ht⟩,hh⟩

end
end PhasePrices.Chain
