module
public import PriceImaginary.Moment

/-!
# Transport of test values by an isomorphism of letter partitions

Only equality of letters is required to be preserved. In particular
the two systems can have different output alphabets.
-/

@[expose] public section

namespace PhasePrices.Imaginary

variable {V V' K K' J J' H : Type*}
    {L : J → V → K} {L' : J' → V' → K'}
    (e : J ≃ J') (v : V ≃ V')
    (h : ∀ j x y, L' (e j) (v x) = L' (e j) (v y) ↔ L j x = L j y)
    (π τ : J → Equiv.Perm H)

def transport (h : ∀ j x y, L' (e j) (v x) = L' (e j) (v y) ↔ L j x = L j y)
    (π τ : J → Equiv.Perm H) :
    {x // Compatible L π τ x} ≃ {x // Compatible L' (π ∘ e.symm) (τ ∘ e.symm) x} where
  toFun x := ⟨(v ∘ x.val.1, v ∘ x.val.2), by
    intro j i
    obtain ⟨t,rfl⟩ := e.surjective j
    simpa only [Function.comp_apply, e.symm_apply_apply, h] using x.property t i⟩
  invFun y := ⟨(v.symm ∘ y.val.1, v.symm ∘ y.val.2), by
    intro t i
    simp only [Function.comp_apply, ← h t, v.apply_symm_apply]
    simpa only [Function.comp_apply, e.symm_apply_apply] using y.property (e t) i⟩
  left_inv _ := by apply Subtype.ext; simp [Function.comp_def]
  right_inv _ := by apply Subtype.ext; simp [Function.comp_def]

include h in
theorem moment_transport [Fintype H] [Finite V] [Finite V']
    {hit : V → ℤ} {hit' : V' → ℤ} (hm : ∀ x, hit' (v x) = hit x) (a : ℂ) :
    moment L' (π ∘ e.symm) (τ ∘ e.symm) hit' a = moment L π τ hit a := by
  classical
  let : Fintype {x // Compatible L π τ x} := Fintype.ofFinite _
  rw [moment_equiv _ _ _ _ _ (transport e v h π τ), moment_equiv _ _ _ _ _ (Equiv.refl _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [imbalance, transport, hm]

end PhasePrices.Imaginary
