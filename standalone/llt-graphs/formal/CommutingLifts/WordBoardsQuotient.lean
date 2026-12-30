module
public import CommutingLifts.WordBoardsTests

/-!
# The universal comparison algebra and its maps to solution rings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial GraphicCuts GraphicCuts.Shift

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

abbrev AlgebraOf (K : R[X]) (t : Parents n) (d : Bounds (Labels n)) :=
  Form n R ⧸ rel K t d

def edgeValue (K : R[X]) (t : Parents n) (d : Bounds (Labels n)) :
    Coordinates n → AlgebraOf K t d :=
  Ideal.Quotient.mk (rel K t d) ∘ MvPolynomial.X

def standard (K : R[X]) (t : Parents n) (d : Bounds (Labels n)) :
    Index n (width d) → AlgebraOf K t d :=
  good n (edgeValue K t d) (width d)

variable {K : R[X]} {t : Parents n} {d : Bounds (Labels n)}

theorem universal (hK : K.Monic) (t : Parents n) (d : Bounds (Labels n)) :
    holds (K.map (algebraMap R (AlgebraOf K t d))) t d (edgeValue K t d) :=
  (rel_iff hK t d (Ideal.Quotient.mk (rel K t d))).mp (by rw [Ideal.mk_ker])

theorem generates (K : R[X]) (t : Parents n) (d : Bounds (Labels n)) :
    Function.Surjective (MvPolynomial.eval₂Hom (algebraMap R (AlgebraOf K t d)) (edgeValue K t d)) := by
  have e : MvPolynomial.eval₂Hom (algebraMap R (AlgebraOf K t d)) (edgeValue K t d) =
      Ideal.Quotient.mk (rel K t d) := by
    ext a
    · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      rfl
    · rw [MvPolynomial.eval₂Hom_X']
      rfl
  rw [e]
  exact Ideal.Quotient.mk_surjective

theorem spans (hK : K.Monic) (dK : K.natDegree = 2)
    (hd : Tight d) (hc : center d (potential n t)) :
    Submodule.span R (Set.range (standard K t d)) = ⊤ := by
  nontriviality (AlgebraOf K t d)
  exact span_eq_top hK dK n t (edgeValue K t d) (width d) (fun i j => by simp [width, add_comm])
    ((universal hK t d).fits hd hc) (generates K t d)

theorem solution (hK : K.Monic) (g : R →+* S) {z : Coordinates n → S}
    (h : holds (K.map g) t d z) :
    ∃ f : AlgebraOf K t d →+* S, (∀ a, f (algebraMap R _ a) = g a) ∧
      ∀ b, f (standard K t d b) = good n z (width d) b := by
  let e := MvPolynomial.eval₂Hom g z
  have hs : e ∘ MvPolynomial.X = z := by ext i; simp [e]
  have hm : rel K t d ≤ RingHom.ker e := by
    rw [rel_iff hK, hs, scalar_eq]
    exact h
  let f := Ideal.Quotient.lift (rel K t d) e (fun a ha => hm ha)
  refine ⟨f,fun a => MvPolynomial.eval₂Hom_C g z a,fun b => ?_⟩
  have he : f ∘ edgeValue K t d = z := hs
  rw [standard, good, term_map, he]
  rfl

end WordBoards

end
end CommutingLifts
