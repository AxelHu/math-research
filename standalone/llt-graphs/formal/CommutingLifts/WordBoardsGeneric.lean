module
public import CommutingLifts.WordBoardsQuotient
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# A basis integrally before any collision of the two parameters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial GraphicCuts GraphicCuts.Shift

variable {R S A B J : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] {n : ℕ} {d : Bounds (Labels n)} {t : Parents n}

theorem pull_independent (g : R →+* S) (hg : Function.Injective g) (f : A →+* B)
    (hf : ∀ c, f (algebraMap R _ c) = algebraMap S _ (g c))
    {v : J → A} {w : J → B} (h : ∀ i, f (v i) = w i) (hw : LinearIndependent S w) :
    LinearIndependent R v := by
  apply linearIndependent_iff'.mpr
  intro s a ha i hi
  have e := congrArg f ha
  rw [map_sum, map_zero] at e
  simp only [Algebra.smul_def, _root_.map_mul, hf, h] at e
  simp only [← Algebra.smul_def] at e
  exact hg ((linearIndependent_iff'.mp hw s (g ∘ a) e i hi).trans (map_zero g).symm)

theorem map_quad (g : R →+* S) (u v : R) :
    (quad u v).map g = quad (g u) (g v) := by
  simp [quad]

theorem separated {u v : R} (e : u ≠ v) {F : Type*} [Field F]
    (g : R →+* F) (hg : Function.Injective g)
    (hd : Tight d) (hl : linked n t d) (hc : center d (potential n t)) :
    LinearIndependent R (standard (quad u v) t d) := by
  let l := algebraMap F (Board n d → F)
  have h := table_holds (g u) (g v) n t d hl hc
  rw [← map_quad, Polynomial.map_map] at h
  obtain ⟨f,hf,he⟩ := solution (monic_quad u v) (l.comp g) h
  exact pull_independent g hg f hf he (on_board (hg.ne e) hd hl hc)

def genericBasis [IsDomain R] {u v : R} (e : u ≠ v)
    (hd : Tight d) (hl : linked n t d) (hc : center d (potential n t)) :
    Module.Basis (Index n (width d)) R (AlgebraOf (quad u v) t d) :=
  Module.Basis.mk (v := standard (quad u v) t d)
    (separated e (algebraMap R (FractionRing R)) (IsFractionRing.injective _ _) hd hl hc)
    (spans (monic_quad u v) (degree_quad u v) hd hc).ge

theorem generic_apply [IsDomain R] {u v : R} (e : u ≠ v)
    (hd : Tight d) (hl : linked n t d) (hc : center d (potential n t))
    (b : Index n (width d)) :
    genericBasis e hd hl hc b = standard (quad u v) t d b := by
  rw [genericBasis, Module.Basis.mk_apply]

end WordBoards

end
end CommutingLifts
