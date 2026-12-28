module
public import CommutingLifts.CollisionsMotion

/-!
# Transfer inclusions and identities between the regular model and all contents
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


variable {H A B : Type*} [LinearOrder H] [Fintype H] [LinearOrder C] [Fintype C]
    [LinearOrder T] [Fintype T] [LinearOrder A] [Fintype A] [LinearOrder B] [Fintype B]
    {g : Grid V C T} {h : Grid W H A} {s t : ℕ}
    {D : g.Setting s} {E : h.Setting t} {π : Part s} {ρ : Part t}
    {x : T → K} {y : A → K} {m n : ℕ}


variable {M : Motion V W K} {e : V ≃ W}

theorem promote [CharZero K] (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    (hM : Carries (M.mat e) (piece D π x m) (piece E ρ y n)) (L : Type*) [LinearOrder L]
    [Fintype L] : Carries (M.onWords L) (atMost D π x L m) (atMost E ρ y L n) := by
  intro v hv
  apply (all_iff E hd ρ y n _).mpr
  intro w
  rw [M.commute e]
  exact hM ((all_iff D hc π x m v).mp hv (w ∘ e))

theorem reduce (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    {w : V → L} (hw : Function.Injective w)
    (hM : Carries (M.onWords L) (atMost D π x L m) (atMost E ρ y L n)) (e : V ≃ W) :
    Carries (M.mat e) (piece D π x m) (piece E ρ y n) := by
  intro v hv
  have ha := Bridge.natural_levels D hc (push_nat K w) π x m hv
  have hb := Bridge.natural_levels E hd (pull_nat K (w ∘ e.symm)) ρ y n (hM ha)
  rw [M.commute e,Function.comp_assoc,e.symm_comp_self,Function.comp_id,pull_push hw] at hb
  exact hb

variable {N : Motion W V K}

omit [LinearOrder L] in
theorem detect_words (v z : Word V L → K)
    (h : ∀ w : V → L, pull K w *ᵥ v = pull K w *ᵥ z) : v = z := by
  funext i
  have hi := congrFun (h (raw i)) (std V 1)
  rw [at_word,at_word] at hi
  exact hi

omit [LinearOrder L] in
theorem promote_left
    (h : ∀ v, N.mat e.symm *ᵥ (M.mat e *ᵥ v) = v) (v : Word V L → K) :
    N.onWords L *ᵥ (M.onWords L *ᵥ v) = v := by
  apply detect_words
  intro w
  rw [N.commute e.symm,M.commute e,Function.comp_assoc,e.symm_comp_self,Function.comp_id,h]

omit [LinearOrder L] in
theorem reduce_left {w : V → L} (hw : Function.Injective w)
    (h : ∀ v, N.onWords L *ᵥ (M.onWords L *ᵥ v) = v) (e : V ≃ W) (v : Std V → K) :
    N.mat e.symm *ᵥ (M.mat e *ᵥ v) = v := by
  have ha := congrArg (fun z => pull K w *ᵥ z) (h ((pull K w)ᵀ *ᵥ v))
  rw [N.commute e.symm,M.commute e,Function.comp_assoc,e.symm_comp_self,Function.comp_id,
    pull_push hw] at ha
  exact ha

end Motion

end Collisions

end
end CommutingLifts
