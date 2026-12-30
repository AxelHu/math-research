module
public import PriceTransfer.Transpose

@[expose] public section

/-!
# Slot action of the canonical masks

The two retained coordinate families undergo the same translation.
All exposed slots and the discarded residual group are fixed.
The relation set on the unexposed slots is contained in a projection
of the original kernel.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

variable {W R G : Type*} [AddCommGroup W] [Fintype W] [AddCommGroup R] [Fintype R]
    [AddCommGroup G] [Fintype G] {I : Type} [LinearOrder I] [Fintype I]

def active (s : I → Bool) := univ.filter fun i => s i = false

lemma block_eval (χ : I → Dual W) (ψ : Dual R) (x : (I → W) × R) :
    puncturedDual (χ, ψ) x = (∏ i, χ i (x.1 i)) * ψ x.2 := by
  change familyDual χ x.1 * ψ x.2 = _
  exact congrArg (· * ψ x.2) (AddChar.sum_apply _ _ _)

def Acts (π : (I → Dual W) →+ G) (s : I → Bool)
    (L : MaskSpace π s →+ (I → W) × R) : Prop :=
  ∀ χ ψ t, puncturedDual (χ, ψ) (L t) = t ((QuotientAddGroup.mk' (exposed π s)) (π χ))

variable {π : (I → Dual W) →+ G} {s : I → Bool}
    {L : MaskSpace π s →+ (I → W) × R}

omit [Fintype G] in
lemma Acts.residual (h : Acts π s L) (t) : (L t).2 = 0 := by
  apply AddChar.forall_apply_eq_zero.mp
  intro ψ
  simpa [block_eval] using h 0 ψ t

omit [Fintype G] in
lemma Acts.eval_letter (h : Acts π s L) (i : I) (ψ : Dual W) (t) :
    ψ ((L t).1 i) = t (QuotientAddGroup.mk' (exposed π s) (π (Pi.single i ψ))) := by
  have he := h (Pi.single i ψ) 0 t
  rw [block_eval, prod_eq_single_of_mem i (mem_univ _), Pi.single_eq_same,
    AddChar.zero_apply, mul_one] at he
  · exact he
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, AddChar.zero_apply]

omit [Fintype G] in
lemma Acts.fixed (h : Acts π s L) (i : I) (hi : i ∉ active s) (t) : (L t).1 i = 0 := by
  apply AddChar.forall_apply_eq_zero.mp
  intro ψ
  rw [h.eval_letter, QuotientAddGroup.mk'_apply]
  have hz : π (Pi.single i ψ) ∈ exposed π s :=
    ⟨Pi.single i ψ, fun j hj =>
      Pi.single_eq_of_ne (fun (e : j = i) => hi (mem_filter.mpr ⟨mem_univ _, e ▸ hj⟩)) _, rfl⟩
  rw [(QuotientAddGroup.eq_zero_iff _).mpr hz, AddChar.map_zero_eq_one]

omit [Fintype G] in
lemma Acts.equal {T : Type*} [AddCommGroup T] [Fintype T]
    {L' : MaskSpace π s →+ (I → W) × T} (h : Acts π s L) (h' : Acts π s L') (t) :
    (L t).1 = (L' t).1 := by
  funext i
  apply AddChar.doubleDualEmb_injective
  exact AddChar.ext _ _ fun ψ => (h.eval_letter i ψ t).trans (h'.eval_letter i ψ t).symm

def move (L : MaskSpace π s →+ (I → W) × R) (i : ↥(active s)) : MaskSpace π s →+ W :=
  (Pi.evalAddMonoidHom (fun _ : I => W) i).comp ((AddMonoidHom.fst _ _).comp L)

lemma Acts.restrict (h : Acts π s L) (x : ↥(active s) → Dual W)
    (hx : combine (move L) x = 0) :
    ∃ z : I → Dual W, π z = 0 ∧ (fun i : ↥(active s) => z i) = x := by
  let A := active s
  let w := join A x 0
  have hw : (fun i : A => w i) = x := join_left ..
  have he : (QuotientAddGroup.mk' (exposed π s)) (π w) = 0 := by
    apply AddChar.forall_apply_eq_zero.mp
    intro t
    rw [← h w 0 t, block_eval, AddChar.zero_apply, mul_one]
    have ht : ∏ i : A, w i ((L t).1 i) = 1 := by
      have eq := congrArg (fun ψ : Dual (MaskSpace π s) => ψ t) hx
      simp only [combine, AddChar.sum_apply, AddChar.compAddMonoidHom_apply,
        AddChar.zero_apply] at eq
      rw [← hw] at eq
      exact eq
    rw [← prod_mul_prod_compl A (fun i => w i ((L t).1 i))]
    rw [show (∏ i ∈ A, w i ((L t).1 i)) = 1 from
      (A.prod_attach (fun i => w i ((L t).1 i))).symm.trans ht, one_mul]
    exact prod_eq_one fun i hi => by
      rw [h.fixed i (mem_compl.mp hi), AddChar.map_zero_eq_one]
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at he
  obtain ⟨v, hv, hv'⟩ := he
  refine ⟨w - v, by rw [map_sub, hv', sub_self], ?_⟩
  funext i
  rw [Pi.sub_apply, hv i (mem_filter.mp i.property).2, sub_zero]
  exact congrFun hw i

end
end PhasePrices.Transfer
