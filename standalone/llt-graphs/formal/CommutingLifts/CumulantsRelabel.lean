module
public import CommutingLifts.CumulantsBivariate

/-!
# The HHL polynomial is independent of the order-preserving column names
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

open Alternant
variable {U : Type*} [LinearOrder U] [LinearOrder T] (e : U ≃o T)
    (h : T → ℕ)

def boxes : Box (h ∘ e) ≃ Box h :=
  Equiv.sigmaCongrLeft (β := fun t => Fin (h t)) e.toEquiv

def pairs : Pairs U ≃ Pairs T :=
  Equiv.subtypeEquiv (Equiv.prodCongr e.toEquiv e.toEquiv)
    (fun _ => e.lt_iff_lt.symm)

theorem attacks_rename (z : Pairs U) (x y : Box (h ∘ e)) :
    attack z x y ↔ attack (pairs e z) (boxes e h x) (boxes e h y) := by
  change _ ↔ ((e x.1 = e z.val.1 ∧ e y.1 = e z.val.2 ∧ x.2.val = y.2.val) ∨
    (e y.1 = e z.val.1 ∧ e x.1 = e z.val.2 ∧ x.2.val = y.2.val + 1))
  simp only [e.injective.eq_iff,attack]

variable [Fintype U] [Fintype T]

theorem inv_rename (w : Box h → L) : inv (w ∘ boxes e h) = inv w := by
  unfold inv
  refine Fintype.sum_equiv (pairs e) _ _ fun z => ?_
  refine congrArg₂ Nat.sub ?_ ?_
  · refine Fintype.card_congr
      (Equiv.subtypeEquiv (Equiv.prodCongr (boxes e h) (boxes e h)) ?_)
    intro x
    exact and_congr_left' (attacks_rename e h z x.1 x.2)
  · apply Fintype.card_congr
    exact { toFun := fun x => ⟨x.val,x.property⟩
            invFun := fun x => ⟨x.val,x.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }

theorem major_rename (w : Box h → L) :
    major (desc (w ∘ boxes e h)) = major (desc w) := by
  unfold major
  exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)

theorem freq_reindex {A B I : Type*} [Fintype A] [Fintype B] (d : A ≃ B) (w : B → I) :
    freq (w ∘ d) = freq w := by
  funext i
  exact Equiv.sum_comp d (fun x => if w x = i then 1 else 0)

theorem enumerate_rename {A B R : Type*} [Fintype A] [Fintype B] [CommRing R]
    {n : ℕ} (d : A ≃ B) (f : (A → Fin n) → R) (g : (B → Fin n) → R)
    (he : ∀ w, f (w ∘ d) = g w) : enumerate f = enumerate g := by
  unfold enumerate
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr d.symm (Equiv.refl _)) _ _ (fun w => ?_)
  have hf := freq_reindex d w
  exact congrArg₂ (fun r c => MvPolynomial.monomial (expVec r) c) hf.symm (he w).symm

theorem modified_rename (n : ℕ) : modified (h ∘ e) n = modified h n := by
  exact enumerate_rename (boxes e h) _ _ (fun w =>
    congrArg₂ mon (inv_rename e h w) (major_rename e h w))

end Ribbon

end Cumulants

end
end CommutingLifts
