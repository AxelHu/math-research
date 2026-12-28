module
public import CommutingLifts.CollisionsArrow

/-!
# The induced chain map in each degree and the map of actual top quotients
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


open Coordinate
variable {D E}

namespace Arrow

variable (F : Arrow D E K)

abbrev complex (D : g.Setting s) (K : Type*) [Field K] := D.F (standard V) K
abbrev term (D : g.Setting s) (K : Type*) [Field K] (d n : ℕ) := System.Term (deg D) d K n


def cochain (n : ℕ) :
    (complex D K).diagram.Vec n →ₗ[K] (complex E K).diagram.Vec n where
  toFun := (complex D K).applyAt (complex E K) F.localMap
  map_add' v u := by
    funext e
    let π := e.1.val.headD ⊤
    exact congrFun (map_add (F.localMap π) (fun i => v ⟨e.1,i⟩) (fun i => u ⟨e.1,i⟩)) e.2
  map_smul' r v := by
    funext e
    let π := e.1.val.headD ⊤
    exact congrFun (map_smul ((F.sends π).specialized.mulVecLin.restrictScalars K) r
      (fun i => v ⟨e.1,i⟩)) e.2

variable (d : ℕ)

def grade (n : ℕ) : term D K d n →ₗ[K] term E K d n :=
  ((complex E K).pull (deg E) d n).comp
    ((F.cochain n).comp ((complex D K).push (deg D) d n))

theorem commute (n : ℕ) (x : (complex D K).diagram.Vec n) :
    (complex E K).applyAt (complex E K) (System.part (deg E) d) (F.cochain n x) =
      F.cochain n ((complex D K).applyAt (complex D K) (System.part (deg D) d) x) := by
  funext e
  exact Degree.preserve (F.sends (e.1.val.headD ⊤)).specialize_degree d (fun i => x ⟨e.1,i⟩) e.2

theorem realizes (n : ℕ) (x : term D K d n) :
    (complex E K).push (deg E) d n (F.grade d n x) =
      F.cochain n ((complex D K).push (deg D) d n x) := by
  rw [grade,LinearMap.comp_apply,LinearMap.comp_apply,System.pushed,F.commute,← System.pushed,
    System.recover]

theorem chain (n : ℕ) (x : term D K d n) :
    (complex E K).diff (deg E) d n (F.grade d n x) =
      F.grade d (n+1) ((complex D K).diff (deg D) d n x) := by
  have ha : (complex D K).Graded (deg D) := g.grade _ D.c D.b D.ok
  have hb : (complex E K).Graded (deg E) := h.grade _ E.c E.b E.ok
  apply (complex E K).push_inj (deg E) d _
  rw [← System.lifts _ _ _ hb,F.realizes,F.realizes,← System.lifts _ _ _ ha]
  exact System.chain_map _ _ F.compatible _

def top : D.RSpace d K →ₗ[K] E.RSpace d K :=
  Submodule.mapQ _ _ (F.grade d (s+1)) (by
    rintro x ⟨y,rfl⟩
    exact ⟨_,F.chain d s y⟩)

theorem on_class (x : term D K d (s+1)) :
    F.top d (D.quotient d (standard V) K x) =
      E.quotient d (standard W) K (F.grade d (s+1) x) := rfl

end Arrow
end Motion

end Collisions

end
end CommutingLifts
