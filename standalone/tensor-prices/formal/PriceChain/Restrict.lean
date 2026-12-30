module
public import PriceChain.Rows

@[expose] public section

/-!
# Invariance of stable rows and extraction after restriction

A phase identity on the whole alphabet gives a simultaneous
congruence on the main chain plus the stable row space, with its
two biadditive observations. The latter depend only on the input
auxiliary phase, including in the case of a fixed auxiliary.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {f : Quadruple X → UnitAddCircle} {g : Quadruple Y → UnitAddCircle}

lemma affine_onto (e : X ≃ₗ[K] Y) (t : Quadruple Y) :
    Function.Surjective (fun z => simultaneous e z + t) := by
  intro w
  refine ⟨fun i => e.symm (w i - t i),?_⟩
  funext i
  change e (e.symm (w i - t i)) + t i = w i
  rw [e.apply_symm_apply,sub_add_cancel]

lemma stable_iff (e : X ≃ₗ[K] Y) (t : Quadruple Y)
    (he : ∀ j x y z, test g j (e x) (e y) (simultaneous e z + t) = test f j x y z)
    (x : X) : x ∈ stableRows K f ↔ e x ∈ stableRows K g := by
  constructor
  · intro hx a j y z w
    obtain ⟨v,rfl⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := affine_onto e t z
    obtain ⟨w,rfl⟩ := affine_onto e t w
    rw [← map_smul,he,he]
    exact hx a j v z w
  intro hx a j y z w
  rw [← he,← he,map_smul]
  exact hx a j (e y) _ _

def attach (S : Submodule K X) : (E × S) →ₗ[K] (E × X) :=
  LinearMap.prod (LinearMap.fst K E S) (S.subtype.comp (LinearMap.snd K E S))

lemma attach_inj (S : Submodule K X) : Function.Injective (attach (E := E) S) :=
  fun _ _ h => Prod.ext (congrArg (Prod.fst : E × X → E) h) (Subtype.ext (congrArg (Prod.snd : E × X → X) h))

lemma restrict_rows (e : (E × X) ≃ₗ[K] (E × Y)) {S : Submodule K X} {T : Submodule K Y}
    (h : ∀ x : E × X, x.2 ∈ S ↔ (e x).2 ∈ T) :
    ∃ d : (E × S) ≃ₗ[K] (E × T), ∀ x, attach T (d x) = e (attach S x) := by
  let d : (E × S) →ₗ[K] (E × T) :=
    { toFun := fun x => ((e (attach S x)).1,⟨_,(h (attach S x)).mp x.2.property⟩)
      map_add' := by
        intro u v
        apply attach_inj T
        exact (e.toLinearMap.comp (attach S)).map_add u v
      map_smul' := by
        intro a u
        apply attach_inj T
        exact (e.toLinearMap.comp (attach S)).map_smul a u }
  have hd (x) : attach T (d x) = e (attach S x) := rfl
  have hi : Function.Injective d := fun x y hxy => attach_inj S (e.injective
    ((hd x).symm.trans ((congrArg (attach T) hxy).trans (hd y))))
  have hs : Function.Surjective d := by
    intro y
    obtain ⟨x,hx⟩ := e.surjective (attach T y)
    refine ⟨(x.1,⟨x.2,(h x).mpr ?_⟩),attach_inj T hx⟩
    rw [hx]
    exact y.2.property
  exact ⟨LinearEquiv.ofBijective d ⟨hi,hs⟩,hd⟩

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    {ξ : K} {A B : Series K E}

lemma RowPair.eval {c d : Bi (ZMod p) (stableRows K f)}
    (hc : RowPair p K f c d) (A : Series K E)
    (x y : E × stableRows K f) (j : Bool) (z : Quadruple (E × X)) :
    test (withAux p A f) j (attach _ x) (attach _ y) z =
      ZMod.toAddCircle (observed (A (if j then 1 else 0)) (if j then d else c) x y) := by
  rw [test,rectangle_aux,observed,map_add,← hc]
  rfl

theorem AffineMatch.rows {c d : Bi (ZMod p) (stableRows K f)}
    {r s : Bi (ZMod p) (stableRows K g)}
    (h : AffineMatch p ξ A B f g) (hf : RowPair p K f c d) (hg : RowPair p K g r s) :
    TraceMatch A B c d r s := by
  obtain ⟨e,t,he⟩ := h
  have ht (j : Bool) (x y : E × X) (z : Quadruple (E × X)) :
      test (withAux p B g) j (e x) (e y) (simultaneous e z + t) =
      test (withAux p A f) j x y z := by
    have hh := local_rectangle he (disjoint_slots ξ j x y) z
    rw [simultaneous_at] at hh
    exact sub_eq_zero.mp hh
  have hs (x : E × X) : x.2 ∈ stableRows K f ↔ (e x).2 ∈ stableRows K g :=
    (rows_aux p A x).symm.trans ((stable_iff e t ht x).trans (rows_aux p B (e x)))
  obtain ⟨u,hu⟩ := restrict_rows e hs
  have eq (x y : E × stableRows K f) (j : Bool) :
      observed (B (if j then 1 else 0)) (if j then s else r) (u x) (u y) =
        observed (A (if j then 1 else 0)) (if j then d else c) x y := by
    have h0 := ht j (attach _ x) (attach _ y) 0
    rw [← hu,← hu,hg.eval,hf.eval] at h0
    exact ZMod.toAddCircle_injective p h0
  exact ⟨u,fun x y => eq x y false,fun x y => eq x y true⟩

end
end PhasePrices.Chain
