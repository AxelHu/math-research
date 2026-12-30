module
public import PriceParity.Average

@[expose] public section

/-!
# All constrained affine pullbacks

The translation is unrestricted. A chosen set of nonzero source
vectors must be killed by the linear part. The set of such maps
is a finite additive group.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

abbrev Vectors (q : Code K I) := {x : q.space // x ≠ 0}

def permitted (q a : Code K I) (s : Set (Vectors q)) :
    AddSubgroup ((q.space →ₗ[K] a.space) × (I → a.space)) where
  carrier := {p | ∀ x ∈ s, p.1 x.val = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro u v h k x hx
    exact (congrArg₂ (·+·) (h x hx) (k x hx)).trans (zero_add _)
  neg_mem' := by
    intro u h x hx
    exact (congrArg Neg.neg (h x hx)).trans neg_zero

abbrev Samples (q a : Code K I) (s : Set (Vectors q)) := ↥(permitted q a s)

instance sampleFinite (q a : Code K I) (s : Set (Vectors q)) : Fintype (Samples q a s) :=
  let f : Samples q a s → (q.space → a.space) × (I → a.space) :=
    fun p => (p.val.1,p.val.2)
  have : Finite (Samples q a s) := Finite.of_injective f (by
    intro p r h
    have hk := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (LinearMap.ext (congrFun (congrArg Prod.fst h))) hk))
  Fintype.ofFinite _

variable {q a b c : Code K I} {s : Set (Vectors q)}

def sampleRoute (L : J → I → K) (p : Samples q a s) : Route L q.space a.space :=
  post p.val.1 (identity L) + fixed L p.val.2

def sample (L : J → I → K) (p : Samples q a s) : Values L q.space :=
  val a.phase (sampleRoute L p)

def distribution (L : J → I → K) (q a : Code K I) (s : Set (Vectors q))
    (k : Values L q.space → ℤ) : ℤ := ∑ p : Samples q a s, k (sample L p)

omit [Fintype J] [Nonempty J] in
lemma route_add (L : J → I → K) (p r : Samples q a s) :
    sampleRoute L (p+r) = sampleRoute L p + sampleRoute L r := by
  apply Subtype.ext
  funext w i
  change (p.val.1 (w i) + r.val.1 (w i)) + (p.val.2 i + r.val.2 i) = _
  exact add_add_add_comm _ _ _ _

omit [Fintype J] [Nonempty J] in
lemma route_zero (L : J → I → K) : sampleRoute L (0 : Samples q a s) = 0 := by
  apply Subtype.ext
  funext w i
  exact zero_add 0

def samplePush (e : a.space ≃ₗ[K] b.space) (t : I → b.space)
    (p : Samples q a s) : Samples q b s :=
  ⟨(e.toLinearMap.comp p.val.1,fun i => e (p.val.2 i)+t i),fun x hx =>
    (congrArg e (p.property x hx)).trans (map_zero e)⟩

def sampleChange (e : a.space ≃ₗ[K] b.space) (t : I → b.space) :
    Samples q a s ≃ Samples q b s where
  toFun := samplePush e t
  invFun := samplePush e.symm (fun i => -e.symm (t i))
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact LinearMap.ext fun x => e.symm_apply_apply (p.val.1 x)
    funext i
    change e.symm (e (p.val.2 i) + t i) + -e.symm (t i) = p.val.2 i
    rw [map_add,e.symm_apply_apply,add_neg_cancel_right]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact LinearMap.ext fun x => e.apply_symm_apply (p.val.1 x)
    funext i
    change e (e.symm (p.val.2 i) + -e.symm (t i)) + t i = p.val.2 i
    rw [map_add,map_neg,e.apply_symm_apply,e.apply_symm_apply,neg_add_cancel_right]

theorem distribution_affine (h : AffineEq L a.phase b.phase)
    (s : Set (Vectors q)) (k : Values L q.space → ℤ) :
    distribution L q a s k = distribution L q b s k := by
  obtain ⟨e,t,he⟩ := h
  apply Fintype.sum_equiv (sampleChange e t)
  intro p
  have hr : post e.toLinearMap (sampleRoute L p) + fixed L t =
      sampleRoute L (sampleChange e t p) := by
    apply Subtype.ext
    funext w i
    change e (p.val.1 (w i) + p.val.2 i) + t i = e (p.val.1 (w i)) + (e (p.val.2 i)+t i)
    rw [map_add,add_assoc]
  apply congrArg k
  rw [sample,sample,pull he,val_affine,hr]


end
end PhasePrices.Parity
