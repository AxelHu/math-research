module
public import CommutingLifts.CollisionsWhole

/-!
# Lifting color partitions back to distinct variables preserves every normalized step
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


variable {s t : ℕ} (D : g.Setting s) (E : h.Setting t)
    (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    (hg : Function.Surjective g.tag) (hh : Function.Surjective h.tag) (x : T → K)


open Bridge

def projectColor (a : Clr (Fintype.card T)) : Clr s :=
  a.elim none (fun j => D.c ((Fintype.equivFin T).symm j))

abbrev spread (π : Part s) : Part (Fintype.card T) := Setoid.comap (projectColor D) π

theorem project_site (i : T) : projectColor D ((separate D).c i) = D.c i := by
  change D.c ((Fintype.equivFin T).symm (Fintype.equivFin T i)) = _
  rw [Equiv.symm_apply_apply]

theorem relate (π : Part s) (i j : T) :
    spread D π ((separate D).c i) ((separate D).c j) ↔ π (D.c i) (D.c j) := by
  change π (projectColor D _) (projectColor D _) ↔ _
  rw [project_site,project_site]

theorem pulled (π : Part s) :
    Setoid.comap (separate D).c (spread D π) = Setoid.comap D.c π :=
  Setoid.ext (relate D π)

theorem monospread {π σ : Part s} (h : σ ≤ π) : spread D σ ≤ spread D π :=
  fun _ _ he => h he

variable (A : Stock V L)

theorem spread_whole (π : Part s) :
    (separate D).whole A K (spread D π) = D.whole A K π := by
  unfold Grid.Setting.whole
  rw [pulled]

omit [Fintype L] in
theorem spread_weight (π : Part s) :
    (separate D).w A (spread D π) = D.w A π := by
  funext i
  unfold Grid.Setting.w Grid.exponent
  simp_rw [relate]
  rfl

theorem spread_charge (π σ : Part s) :
    ((separate D).R A K).display.P (spread D π) (spread D σ) = (D.R A K).display.P π σ := by
  let U := (g.tableData A (separate D).c D.b D.ok).edges K
  let R := (g.tableData A D.c D.b D.ok).edges K
  change (∏ d, U.z d ^ U.lost (spread D π) (spread D σ) d (D.b d)) =
    ∏ d, R.z d ^ R.lost π σ d (D.b d)
  apply prod_congr rfl
  intro d _
  change U.z d ^ (if Restrictions.Split (spread D π) (spread D σ)
    ((separate D).c d.val.1) ((separate D).c d.val.2) then D.b d else 0) =
      R.z d ^ (if Restrictions.Split π σ (D.c d.val.1) (D.c d.val.2) then D.b d else 0)
  simp only [Restrictions.Split,relate]
  rw [show U.z d = R.z d from rfl]
  have agree (p : Prop) (k l : Decidable p) (a : ℕ) :
      @ite ℕ p k a 0 = @ite ℕ p l a 0 := by rw [Subsingleton.elim k l]
  exact congrArg (fun n : ℕ => R.z d ^ n) (agree _ _ _ _)

theorem spread_step (π σ : Part s) (h : σ ≤ π) :
    ((separate D).R A K).display.step (spread D π) (spread D σ) (monospread D h) =
    (D.R A K).display.step π σ h := by
  have hx := (separate D).transition A (K := K) _ _ (monospread D h)
  have hy := D.transition A (K := K) _ _ h
  dsimp only at hx hy
  rw [spread_whole,spread_whole,spread_charge,hy] at hx
  exact D.cancel A σ ((smul_right_injective _ ((D.R A K).display.nonvanish π σ h)) hx).symm

end Motion

end Collisions

end
end CommutingLifts
