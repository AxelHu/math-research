module
public import CommutingLifts.CollisionsInterchange

/-!
# Specialization, equivariance and maps of the first paper's color complexes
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


variable {D E} {P : Matrix (Std W) (Std V) K} {π σ : Part s}


open Coordinate

omit [Fintype T] in
theorem identify (he : D.c = E.c) : D.identify K = E.identify K := by
  rw [Grid.Setting.identify,Grid.Setting.identify,he]

namespace Moves

theorem colored (hp : Moves D E P π) (hq : Moves D E P σ) (h : σ ≤ π) (he : D.c = E.c) :
    (E.F (standard W) K).T π σ h * hp.specialized =
      hq.specialized * (D.F (standard V) K).T π σ h := by
  have ht := congrArg (fun B => B.map (D.identify K)) (hp.natural hq h)
  rw [D.map_prod,D.map_prod,leg_color D] at ht
  have hu : (leg E K π σ h).map (D.identify K) = (E.F (standard W) K).T π σ h := by
    rw [identify he,leg_color]
  rw [hu] at ht
  exact ht

theorem colored_undo {Q : Matrix (Std V) (Std W) K} (hp : Moves D E P π)
    (hq : Moves E D Q π) (he : P * Q = 1) (hc : D.c = E.c) :
    hp.specialized * hq.specialized = 1 := by
  rw [specialized,specialized,← identify hc,← D.map_prod,hp.undo hq he,Matrix.map_one]
  · exact map_zero _
  · exact map_one _

theorem colored_action (hp : Moves D E P π) (e : V ≃ W) (hc : D.c = E.c)
    (he : P.mulVecLin ∈ Virtual.hom (representation V K) (Types.change e (representation W K)))
    (τ : Perm V) :
    hp.specialized * D.choose (act_nat K τ) π =
      E.choose (act_nat K (e.permCongr τ)) π * hp.specialized := by
  rw [specialized,Grid.Setting.choose,Grid.Setting.choose,← identify hc,← D.map_prod,
    ← D.map_prod,hp.intertwine e he τ]

def step (hp : Moves D E P π) :
    (Tab g → Pol K s) →+ (Tab h → Pol K s) := hp.specialized.mulVecLin.toAddMonoidHom

end Moves

/-- A map on all color partitions at once. -/
structure Arrow (D : g.Setting s) (E : h.Setting s) (K : Type*) [Field K] where
  matrix : Matrix (Std W) (Std V) K
  colors : D.c = E.c
  sends : ∀ π, Moves D E matrix π

namespace Arrow

variable (F : Arrow D E K)

def localMap (π : Part s) := (F.sends π).step

theorem compatible : (D.F (standard V) K).Compatible (E.F (standard W) K) F.localMap := by
  intro π x
  change _ *ᵥ ((F.sends π).specialized *ᵥ x) = (F.sends ⊥).specialized *ᵥ _
  rw [mulVec_mulVec,mulVec_mulVec,(F.sends π).colored _ _ F.colors]

end Arrow
end Motion

end Collisions

end
end CommutingLifts
