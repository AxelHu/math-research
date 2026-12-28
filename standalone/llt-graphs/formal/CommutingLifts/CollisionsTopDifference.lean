module
public import CommutingLifts.CollisionsSurject
public import CommutingLifts.CumulantsPositive

/-!
# A surjection on the graded quotients gives the full normalized Schur-positive difference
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

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


open Bridge
variable {s : ℕ} (D : g.Setting s) (E : h.Setting s)


open Cumulative Cumulants.Alternant Polynomial

theorem score_cumulant (K : Type*) [Field K] [CharZero K] {m : ℕ}
    (a : Fin m → ℕ) (ha : Antitone a) (d : ℕ) :
    (schurCoeff a (D.cumulant m)).coeff d = Types.score (D.rep d K) a := by
  obtain ⟨_,_,_,h⟩ := D.llt_cumulant K
  obtain ⟨F,hf,_,_,_,hs,_⟩ := h m
  have he := mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (Alternant.nonzero s))
    ((D.normalization m).symm.trans hf)
  obtain ⟨p,hp,hc⟩ := hs a ha
  rw [he,hp,Polynomial.coeff_map,Nat.coe_castRingHom]
  exact hc d

theorem expanded_cumulant (m : ℕ) :
    Expanded (Fintype.card V) (D.cumulant m) := by
  obtain ⟨p,hp,he⟩ := D.schur_positive m
  exact he.trans (sum_congr rfl fun a ha => by rw [hp a (member.mp ha).1])

variable {D E} [CharZero K]

/-- The kernel in each weight accounts for the whole difference of normalized cumulants. -/
theorem Arrow.positive (F : Arrow D E K) (e : V ≃ W)
    (he : F.matrix.mulVecLin ∈ Virtual.hom (representation V K)
      (Types.change e (representation W K)))
    {Q : Matrix (Std V) (Std W) K} (hq : Moves E D Q ⊥) (hu : F.matrix * Q = 1) (m : ℕ) :
    Difference (Fintype.card V) 0 (D.cumulant m) (E.cumulant m) := by
  have ht := expanded_cumulant E m
  rw [← Fintype.card_congr e] at ht
  apply difference (expanded_cumulant D m) ht
  intro a ha
  have hp (d : ℕ) :
      0 ≤ (schurCoeff a (D.cumulant m) - schurCoeff a (E.cumulant m)).coeff d := by
    rw [coeff_sub,sub_nonneg,score_cumulant D K a ha,score_cumulant E K a ha,
      ← Types.change_score e (E.rep d K)]
    have : Module.Finite K (D.RSpace d K) := (D.LLT_product K).choose_spec.1 d
    have : Module.Finite K (E.RSpace d K) := (E.LLT_product K).choose_spec.1 d
    exact Types.quotient (F.equivariant e he d) (F.surjective hq hu d) ha
  obtain ⟨p,hp⟩ := Alternant.natural _ hp
  exact ⟨p,by rw [pow_zero,one_mul]; exact hp.symm⟩

end Motion

end Collisions

end
end CommutingLifts
