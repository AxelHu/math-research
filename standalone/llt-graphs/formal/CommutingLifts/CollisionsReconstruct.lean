module
public import CommutingLifts.CollisionsGround

/-!
# Reconstruction from the one-piece spaces and the two-piece filtrations alone
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)

attribute [local instance high] regionEq


open Bridge Filtered

variable {g} (D : g.Setting s) {u : T → K}

/-- Only the two diagrams and the restriction of the tuple's shift to
their mutual edge enter this filtration. -/
def two (u : T → K) (e : Edge T) (L : Type*) [LinearOrder L] [Fintype L] :=
  atMost (restrict (pair e) D) (onePair D.c e) (u ∘ Subtype.val) L

def OnPair (u : T → K) (e : Edge T) (n : ℕ) (v : Word V L → K) :=
  ∀ y, sectionAt g (pair e) y v ∈ two D u e L n

theorem flag_iff (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hu : Function.Injective u) (e : Edge T) (n : ℕ) (x : Word V L → K) :
    x ∈ flag D (Stock.all V L) K e n ↔ x ∈ fixedSpace D u L ∧ OnPair D u e n x := by
  rw [flag_at D _ hc hg e (generic_point D hu _) n]
  exact section_iff (pair e) D (onePair D.c e) hc hg (support_pair D hc e)
    (generic_point D hu _) n x

/-- Reconstruction from the actual one- and two-piece subspaces.
The first test uses ordinary polynomial coefficients. In the second
test the coordinate indexed by the smaller endpoint is the difference.
Every remaining letter is held fixed independently. -/
theorem reconstruction (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hu : Function.Injective u) (π : Part s) (x : Word V L → MvPolynomial T K) :
    x ∈ space D (Stock.all V L) K π ↔
      (∀ m i, OnSite D u (rowCoeff x m) i) ∧
      ∀ e, joins D.c π e → ∀ m, OnPair D u e (m e.val.1) (term e x m) := by
  rw [coefficients D _ hc hg]
  have he : x ∈ space D (Stock.all V L) K ⊥ ↔ ∀ m i, OnSite D u (rowCoeff x m) i := by
    rw [bottom_terms D _ hc u]
    exact forall_congr' fun m => singles D hc hg (u := u) (rowCoeff x m)
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨he.mp hx,fun e hj m => ((flag_iff D hc hg hu _ _ _).mp (h e hj m)).2⟩
  · rintro ⟨hx,h⟩
    refine ⟨he.mpr hx,fun e hj m => (flag_iff D hc hg hu _ _ _).mpr ?_⟩
    exact ⟨root_terms D _ hc u (he.mpr hx) e m,h e hj m⟩

end Split

end Collisions

end
end CommutingLifts
