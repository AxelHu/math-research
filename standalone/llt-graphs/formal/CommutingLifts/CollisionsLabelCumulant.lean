module
public import CommutingLifts.CollisionsLabelOrdinary

/-!
# The cumulant inequality without any ordering restriction on the matching
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


namespace Flow

open Motion.Arrow
variable {A B} (c : I → Clr s)
    {P : Matrix (Std B.V) (Std A.V) K} (hf : Flow A B P)
    {Q : Matrix (Std A.V) (Std B.V) K} (hb : CarriesAt B A Q c ⊥) (hr : P * Q = 1)

omit [Fintype I]
include hf hb hr

theorem cochain_surj : Function.Surjective (hf.cochain c (s+1)) := by
  intro v
  let w : (complex (A.setting c) K).diagram.Vec (s+1) :=
    fun e => (hb.spec *ᵥ (fun i => v ⟨e.1,i⟩)) e.2
  refine ⟨w,?_⟩
  funext e
  change ((hf.all c (e.1.val.headD ⊤)).spec *ᵥ
    (hb.spec *ᵥ (fun i => v ⟨e.1,i⟩))) e.2 = v e
  rw [starts_bottom,mulVec_mulVec,(hf.all c ⊥).spec_undo hb hr,Matrix.one_mulVec]

theorem surjective (d : ℕ) : Function.Surjective (hf.top c d) := by
  intro x
  obtain ⟨y,rfl⟩ := (B.setting c).surj d (standard B.V) K x
  obtain ⟨v,hv⟩ := hf.cochain_surj c hb hr ((complex (B.setting c) K).push
    (deg (B.setting c)) d (s+1) y)
  refine ⟨(A.setting c).quotient d _ K ((complex (A.setting c) K).pull
    (deg (A.setting c)) d (s+1) v),?_⟩
  rw [hf.on_class,← hf.retracts,hv,System.recover]

end Flow

open Cumulative Cumulants.Alternant Polynomial

/-- The comparison may change arbitrarily many pairs at once. There is
no forest hypothesis here. Transfers inside each color must be reversible. -/
theorem cumulant (hs : SameSingles A B) (hm : ∀ d, B.Simple d) (hp : ∀ d, A.Order B d)
    (c : I → Clr s) (hb : ∀ d : Edge I, c d.val.1 = c d.val.2 → B.Order A d) (m : ℕ) :
    Difference (Fintype.card A.V) 0 ((A.setting c).cumulant m) ((B.setting c).cumulant m) := by
  obtain ⟨F⟩ := identify A B (K := ℚ) hs
  have hf := F.move hs hm hp
  have hr := F.unchanged hs hm c ⊥ hb
  have ht := Motion.expanded_cumulant (B.setting c) m
  rw [← Fintype.card_congr F.e] at ht
  apply Cumulative.difference (Motion.expanded_cumulant _ m) ht
  intro a ha
  have he (d : ℕ) :
      0 ≤ (schurCoeff a ((A.setting c).cumulant m) - schurCoeff a ((B.setting c).cumulant m)).coeff d := by
    rw [coeff_sub,sub_nonneg,score_cumulant _ ℚ a ha,score_cumulant _ ℚ a ha,
      ← Types.change_score F.e ((B.setting c).rep d ℚ)]
    have hi : hf.top c d ∈ Virtual.hom ((A.setting c).rep d ℚ)
        (Types.change F.e ((B.setting c).rep d ℚ)) :=
      fun σ => hf.equivariant c d _ _ (F.action_eq σ)
    have : Module.Finite ℚ ((A.setting c).RSpace d ℚ) :=
      ((A.setting c).LLT_product ℚ).choose_spec.1 d
    have : Module.Finite ℚ ((B.setting c).RSpace d ℚ) :=
      ((B.setting c).LLT_product ℚ).choose_spec.1 d
    exact Types.quotient hi (hf.surjective c hr F.rev d) ha
  obtain ⟨p,he⟩ := Alternant.natural _ he
  exact ⟨p,by rw [pow_zero,one_mul]; exact he.symm⟩

end Labelled

end Collisions

end
end CommutingLifts
