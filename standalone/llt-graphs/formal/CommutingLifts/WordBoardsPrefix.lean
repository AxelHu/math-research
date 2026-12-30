module
public import CommutingLifts.WordBoardsLayer

/-!
# Multiplying an earlier coefficient by the fixed power at the last vertex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial ThreeLane.Step GraphicCuts GraphicCuts.Shift

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]

theorem eval_span (g : R →+* S) (n : ℕ) (z : Coordinates n → S) (D : AddSubgroup S)
    (h : ∀ (u : Orders n) (a : R), g a * term n z u ∈ D)
    (F : Form n R) : MvPolynomial.eval₂Hom g z F ∈ D := by
  induction n generalizing D with
  | zero =>
    induction F using MvPolynomial.induction_on with
    | C a => simpa [term] using h () a
    | add f u hf hu => rw [map_add]; exact D.add_mem hf hu
    | mul_X f i _ => cases i
  | succ n ih =>
    apply eval_all g z D _ F
    intro k a
    apply ih (suffix z) (D.comap (AddMonoidHom.mulRight (z none ^ k))) _ a
    intro v b
    change g b * term n (suffix z) v * z none ^ k ∈ D
    rw [mul_assoc]
    exact h (k,v) b

def coeff (n : ℕ) (a : R) (u : Orders n) : Form n R :=
  MvPolynomial.C a * term n MvPolynomial.X u

theorem coeff_in (n : ℕ) (g : R →+* S) (z : Coordinates n → S) (u : Orders n) (a : R) :
    MvPolynomial.eval₂Hom g z (coeff n a u) = g a * term n z u := by
  rw [coeff, _root_.map_mul, MvPolynomial.eval₂Hom_C, eval_term]

theorem coeff_out (n : ℕ) (g : Form n R →+* S) (u : Orders n) (a : R) :
    g (coeff n a u) = (g.comp MvPolynomial.C) a * term n (g ∘ MvPolynomial.X) u := by
  rw [coeff, _root_.map_mul, term_map]
  rfl

theorem layer_full (f : A →+* S) (x : S) (k : ℕ) (D : AddSubgroup S) (a : A)
    (hn : lead f x k = ⊤) : reduce f x k a ∈ layer f x k D := by
  have he : reduce f x k a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hn]; trivial)
  rw [he]
  exact AddSubgroup.zero_mem _

variable {n : ℕ} {g : R →+* S} {z : Coordinates (n+1) → S}
    {K : R[X]} {t : Parents (n+1)} {L : Square (Labels (n+1))} {k : ℕ}

def fits (n : ℕ) (T : S[X]) (t : Parents n) (z : Coordinates n → S) (L : Square (Labels n)) :=
  (∀ i, eval (z i) T = 0) ∧ tests T L (branch n t z)

theorem prefix_fit (hK : K.Monic) (dK : K.natDegree = 2) (hs : Sym L)
    (h : fits (n+1) (K.map g) t z L)
    (hn : lead (MvPolynomial.eval₂Hom g (suffix z)) (z none) k ≠ ⊤) :
    let q := reduce (MvPolynomial.eval₂Hom g (suffix z)) (z none) k
    legal L k ∧ fits n (K.map (q.comp MvPolynomial.C)) t.2 (q ∘ MvPolynomial.X) (project L k) := by
  let f := MvPolynomial.eval₂Hom g (suffix z)
  let _ := not_empty hn
  let _ := g.domain_nontrivial
  have eg : (K.map (MvPolynomial.C : R →+* Form n R)).map f = K.map g := by
    rw [Polynomial.map_map, scalar_eq]
  have ex : f ∘ MvPolynomial.X = suffix z := by ext i; simp [f]
  have e := eliminate (hK.map (MvPolynomial.C : R →+* Form n R)) (scalar_quad hK dK n)
    (f := f) (x := z none) (by rw [eg]; exact h.1 _) (fun i => branch_monic n t.2
      (MvPolynomial.X : Coordinates n → Form n R) i) (p := t.1)
    hs (by rw [eg, attach_eq n f t _ z ex]; exact h.2) hn
  refine ⟨e.1,fun i => ?_,?_⟩
  · rw [← Polynomial.map_map]
    apply descend_root (x := z none) (f := f) (a := MvPolynomial.X i) _ k
    rw [eg, show f (MvPolynomial.X i) = z (some i) from congrFun ex i]
    exact h.1 _
  · simpa only [Polynomial.map_map, branch_map] using e.2

end WordBoards

end
end CommutingLifts
