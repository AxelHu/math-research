module
public import PriceFrame.Labels

@[expose] public section

/-!
# Exact sizes of the quotient and its fibres

For either information set, the quotient label and the values on
that set specify the entire word bijectively. This is independent of
the ambient relation rank before puncturing.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer

variable {I D F : Type} [DecidableEq I] [Fintype I] [Field F]
    {W : Type*} [AddCommGroup W] {R : Submodule F (I → F)}

omit [DecidableEq I] in
def interpolation {B : Finset I} (hb : Detects R B) (hs : B.card = finrank F R) :
    R ≃ₗ[F] (↥B → F) :=
  LinearEquiv.ofInjectiveOfFinrankEq ((restrictTo F B).comp R.subtype)
    (fun x y he => Subtype.ext (sub_eq_zero.mp (hb (x.val - y.val)
      (R.sub_mem x.property y.property) (fun i hi => sub_eq_zero.mpr (congrFun he ⟨i,hi⟩)))))
    (by rw [finrank_pi, Fintype.card_coe, hs])

namespace Cut

variable (P : Cut R) (e : Dual W ≃+ (D → F))
    {B : Finset P.Q} (hb : Detects (puncture R P.Q) B)
    (hs : B.card = finrank F (puncture R P.Q))

include hb hs in
theorem prescribe (v : ↥B → Dual W) :
    ∃ x, P.project e x = 0 ∧ ∀ i : B, x i.val = v i := by
  let L := interpolation hb hs
  let a (d : D) (i : B) := e (v i) d
  let z (d : D) := L.symm (a d)
  let x (i : P.Q) := e.symm (fun d => (z d).val i)
  have hx (i : P.Q) (d : D) : e (x i) d = (z d).val i :=
    congrFun (e.apply_symm_apply _) d
  refine ⟨x,?_,?_⟩
  · funext d
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (funext (fun i => hx i d)).symm ▸ (z d).property
  intro i
  apply e.injective
  funext d
  exact (hx i.val d).trans (congrFun (L.apply_symm_apply (a d)) i)

/-- A systematic parametrization of all words by their common label
and their restriction to one information set. -/
def systematic (hb : Detects (puncture R P.Q) B)
    (hs : B.card = finrank F (puncture R P.Q)) :
    (↥P.Q → Dual W) ≃ (P.Label D × (↥B → Dual W)) := by
  refine Equiv.ofBijective (fun x => (P.project e x,fun i => x i.val)) ⟨?_,?_⟩
  · intro x y he
    apply sub_eq_zero.mp
    apply P.determines e hb
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst he)
    exact fun i hi => sub_eq_zero.mpr (congrFun (congrArg Prod.snd he) ⟨i,hi⟩)
  rintro ⟨u,v⟩
  obtain ⟨x,hx⟩ := P.onto e u
  obtain ⟨y,hy,hb'⟩ := P.prescribe e hb hs (fun i => v i - x i.val)
  exact ⟨y + x,Prod.ext (by dsimp only; rw [map_add,hy,zero_add,hx])
    (funext fun i => (congrArg (· + x i.val) (hb' i)).trans (sub_add_cancel _ _))⟩

variable [Fintype W]

include e in
theorem label_card [Fintype (P.Label D)] :
    Fintype.card (P.Label D) * Fintype.card W ^ (P.left.card) =
      Fintype.card W ^ P.Q.card := by
  have h := Fintype.card_congr (P.systematic e P.first P.size_left)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_coe, AddChar.card_eq] at h
  exact h.symm

end Cut

end
end PhasePrices.Frame
