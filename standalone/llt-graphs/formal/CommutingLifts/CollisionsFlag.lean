module
public import CommutingLifts.CollisionsExpansion
public import CommutingLifts.CollisionsChange

/-!
# Reconstruction by the coefficient conditions in every degree and every content
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Bridge

variable {K T V C L : Type*} [LinearOrder T]
    [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


open Filtered

/-- Evaluate the frame, leaving the homogeneous generator degrees as a
separate filtration index. -/
def scalar (u : T → K) (π : Part s) := (frame D A K π).map (eval u)

def levels (u : T → K) (π : Part s) := low (scalar D A u π) (D.w A π)

/-- The pair filtration in the ambient space on all words. -/
def flag (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (e : Edge T) := levels D A (point K e) (onePair D.c e)

theorem flag_mono (e : Edge T) : Monotone (flag D A K e) := low_mono _ _

theorem centered_form (hc : Function.Injective D.c) (e : Edge T) :
    ((frame D A K (onePair D.c e)).map (center K (line e))) =
      atRoot (scalar D A (point K e) (onePair D.c e)) (D.w A (onePair D.c e)) (delta K e) := by
  apply Matrix.ext
  intro w i
  exact on_line (frame_degree D A (K := K) hc _ w i) e

theorem pair_image (hc : Function.Injective D.c) (hg : Function.Surjective g.tag) (e : Edge T) :
    space D A K (onePair D.c e) =
      (atRoot (scalar D A (point K e) (onePair D.c e))
        (D.w A (onePair D.c e)) (delta K e)).mulVecLin.range := by
  rw [← centered_form D A hc]
  exact (change_frame D A hc hg _ _ (line_constant D hc e)).symm

/-- The intrinsic definition, independent of the frame used to compute it. -/
theorem flag_test (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (e : Edge T) (n : ℕ) (v : A.Word → K) :
    v ∈ flag D A K e n ↔
      Filtered.lift (delta K e) n v ∈ space D A K (onePair D.c e) := by
  rw [pair_image D A hc hg]
  exact (test_root _ _ e n v).symm

/-- Concrete reconstruction over distinct diagram coordinates. -/
theorem coefficients (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (π : Part s) (x : A.Word → MvPolynomial T K) :
    x ∈ space D A K π ↔ x ∈ space D A K ⊥ ∧
      ∀ e : Edge T, joins D.c π e → ∀ m, term e x m ∈ flag D A K e (m e.val.1) := by
  rw [intersection D A hc]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro e
  rw [pair_image D A hc hg,all_terms]
  rfl

end Bridge

end Collisions

end
end CommutingLifts
