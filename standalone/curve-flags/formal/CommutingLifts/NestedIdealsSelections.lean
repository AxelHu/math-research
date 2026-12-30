module

public import CommutingLifts.NestedIdealsAlternants

/-!
# Realizing the previous columns in the product ideal

Each extra point has an x and a y variable. A polynomial in these
variables with coefficients in J_*^a J^(h-a) evaluates to an element
of the left side of Theorem 2.1. This is the extended ideal under the
coefficient inclusion, evaluated at each allowed word. The origin
condition used in the independence proof follows from this realization.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

variable {σ W : Type*}

abbrev Selected (σ ι R : Type*) [CommRing R] :=
  MvPolynomial (σ × Bool) (XYRing ι R)

def coordinate (i : ι) (b : Bool) : XYRing ι R :=
  if b then C (X i) else X i

def specialize (w : σ → ι) : Selected σ ι R →+* XYRing ι R :=
  eval₂Hom (RingHom.id _) (fun t => coordinate (w t.1) t.2)

theorem specialize_C (w : σ → ι) (P : XYRing ι R) :
    specialize w (C P) = P := eval₂Hom_C _ _ _

theorem specialize_X (w : σ → ι) (t : σ × Bool) :
    (specialize w (X t) : XYRing ι R) = coordinate (w t.1) t.2 :=
  eval₂Hom_X' _ _ _

theorem specialize_mem {I : Ideal (XYRing ι R)} {P : Selected σ ι R}
    (hp : P ∈ Ideal.map C I) (w : σ → ι) : specialize w P ∈ I := by
  have hi : Ideal.map C I ≤ Ideal.comap (specialize w) I := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change specialize w (C a) ∈ I
    rw [specialize_C]
    exact ha
  exact hi hp

variable [Fintype ι]

/-- An element of J_*^a J^(h−a) A_l, with words parametrized by W. -/
def InProduct (words : W → σ → ι) (a h : ℕ) (v : W → XYRing ι R) : Prop :=
  ∃ P : Selected σ ι R, P ∈ Ideal.map C (productIdeal ι R a h) ∧
    ∀ w, specialize (words w) P = v w

theorem InProduct.origin {words : W → σ → ι} {a h : ℕ} {v : W → XYRing ι R}
    (hv : InProduct words a h v) (w : W) (i : ι) :
    v w ∈ marked i R ^ a := by
  obtain ⟨P,hp,he⟩ := hv
  rw [← he w]
  exact product_marked a h i (specialize_mem hp _)

namespace Stage

/-- Independence with the marked-point hypothesis obtained from the
previous product-ideal membership, for either model of word selection. -/
theorem product_candidates_independent {J : Type*} [LinearOrder J]
    {B : Stage ι R J W} (words : W → σ → ι) (h : ℕ)
    (hprod : ∀ j, InProduct words B.a h (B.table j))
    (hdist : ∀ p ∈ B.edges, p.1 ≠ p.2)
    (hlead : ∀ j, (B.table j (B.word j)).coeff (B.power j) = B.diagonal j)
    (hearlier : ∀ j k, j < k → (B.table k (B.word j)).coeff (B.power j) = 0) :
    LinearIndependent R (candidate (B := B)) :=
  candidates_independent ⟨hdist,hlead,hearlier,fun j w i => (hprod j).origin w i⟩

end Stage
end
end CommutingLifts.NestedIdeals
