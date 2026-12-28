module
public import CommutingLifts.CollisionsRealize

/-!
# Extending matches of the one-piece representations to all words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W Z : Type u} {K T C L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]


open Types Virtual

variable (e : V ≃ W) (K : Type*) [Field K]

def single : Motion V W K where
  J := PUnit
  slot _ := e
  wt _ := 1

omit [LinearOrder W] [Fintype W] in
theorem single_eval (x : Std V → K) (τ : Perm W) :
    ((single e K).mat e *ᵥ x) (std W τ) = x (std V (e.permCongr.symm τ)) := by
  rw [eval]
  dsimp only [single]
  erw [sum_eq_single_of_mem PUnit.unit (mem_univ _),one_mul]
  · rfl
  · exact fun j _ hj => (hj (Subsingleton.elim _ _)).elim

theorem single_left (x : Std V → K) :
    (single e.symm K).mat e.symm *ᵥ ((single e K).mat e *ᵥ x) = x := by
  funext v
  obtain ⟨σ,rfl⟩ := (std V).surjective v
  rw [single_eval,single_eval,permCongr_symm e.symm,symm_symm,symm_apply_apply]

theorem score_regular [CharZero K] {m : ℕ} {a : Fin m → ℕ} (ha : Antitone a) :
    score (representation V K) a = score (change e (representation W K)) a := by
  refine equivalent (equivariant e (single e K)) ?_ ha
  refine Function.bijective_iff_has_inverse.mpr ⟨((single e.symm K).mat e.symm).mulVecLin,?_,?_⟩
  · exact fun x => single_left e K x
  · exact fun x => single_left e.symm K x

variable {K} [CharZero K] {S : Submodule K (Std V → K)} {U : Submodule K (Std W → K)}
    (hs : Invariant S) (ht : Invariant U)

structure Agreement (e : V ≃ W) (S : Submodule K (Std V → K)) (U : Submodule K (Std W → K)) where
  forward : Motion V W K
  back : Motion W V K
  fwd : Carries (forward.mat e) S U
  inv : Carries (back.mat e.symm) U S
  left : ∀ x, back.mat e.symm *ᵥ (forward.mat e *ᵥ x) = x
  right : ∀ x, forward.mat e *ᵥ (back.mat e.symm *ᵥ x) = x

/-- Agreement on separated characteristics permits the same operation
on every alphabet, with a genuine inverse on the whole function space. -/
theorem match_summands {m : ℕ} (hm : Fintype.card V ≤ m)
    (he : ∀ a : Fin m → ℕ, Antitone a → score (act hs) a = score (act ht) a) :
    Nonempty (Agreement e S U) := by
  obtain ⟨I,hI⟩ := Types.retract (inclusion hs) (Submodule.subtype_injective _)
  obtain ⟨J,hJ⟩ := Types.retract (change_hom e (inclusion ht)) (Submodule.subtype_injective _)
  obtain ⟨F,hf,hb⟩ := extend_iso hm I J (fun a ha => by rw [change_score,he a ha])
    (fun _ ha => score_regular e K ha)
  rw [hI,hJ] at hf hb
  have hr := realize e F.fwd F.ht
  have hl := realize e.symm F.inv (backward e F.hi)
  refine ⟨operator e F.fwd,operator e.symm F.inv,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := hf ⟨x,hx⟩
    rw [hr]
    exact (show F.fwd x = y.val from hy).symm ▸ y.property
  · intro y hy
    obtain ⟨x,hx⟩ := hb ⟨y,hy⟩
    rw [hl]
    exact (show F.inv y = x.val from hx).symm ▸ x.property
  · intro x
    rw [hl,hr,F.left]
  · intro y
    rw [hr,hl,F.right]

end Motion

end Collisions

end
end CommutingLifts
