module
public import CommutingLifts.GraphicCutsProducts
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Explicit witnesses with prescribed least coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Shift

open MvPolynomial

variable {K : Type*} [CommRing K]

/-- The current variable takes its lowest exponent; the coefficient
at that exponent satisfies the same test on the remaining variables. -/
def First : (n : ℕ) → Orders n → Form n K → Prop
  | 0, _, f => f = 1
  | n+1, u, f => ∃ g, f = X none ^ u.1 * g ∧
      First n u.2 (restrict K (Coordinates n) g)

theorem product_first (K : Type*) [CommRing K] {E : Type*} [DecidableEq E]
    (n : ℕ) (B : Square (Labels n)) (P : Labels n → Finset E) (u : Orders n)
    (h : Paths B P) (hu : Reads n B u) : First n u (product K n P) := by
  induction n with
  | zero =>
    have ha : active P = ∅ := by
      have he : P () = ∅ := card_eq_zero.mp ((h.depth ()).trans hu)
      ext e
      rw [active_mem, iff_false_intro (notMem_empty _), iff_false]
      rintro ⟨⟨⟩,hm⟩
      simp [he] at hm
    change product K 0 P = 1
    simp [product, ha]
  | succ n ih =>
    obtain ⟨⟨a, hp⟩,hu⟩ := hu
    obtain ⟨f,he,hf⟩ := product_step K n h hp
    refine ⟨f, he, ?_⟩
    rw [hf]
    exact ih _ _ _ h.previous hu

abbrev Index (n : ℕ) (L : Square (Labels n)) := {u // Accepted n L u}

def shape {n : ℕ} {L : Square (Labels n)} (h : Sym L) (u : Index n L) :=
  (exists_normal n L u.val h u.property).choose

theorem shape_spec {n : ℕ} {L : Square (Labels n)} (h : Sym L) (u : Index n L) :
    Normal (shape h u) L ∧ Reads n (shape h u) u.val :=
  (exists_normal n L u.val h u.property).choose_spec

def poly (K : Type*) [CommRing K] {n : ℕ} {L : Square (Labels n)} (h : Sym L) (u : Index n L) :=
  product K n (path (shape h u))

theorem poly_spec (K : Type*) [CommRing K] {n : ℕ} {L : Square (Labels n)}
    (h : Sym L) (u : Index n L) :
    edges L (directions K n) (poly K h u) ∧ First n u.val (poly K h u) := by
  obtain ⟨t,hr⟩ := shape_spec h u
  exact ⟨product_edges K n t.toTree.paths t.fits, product_first K n _ _ _ t.toTree.paths hr⟩

def space (K : Type*) [CommRing K] (n : ℕ) (L : Square (Labels n)) :
    Submodule K (Form n K) where
  carrier := {f | edges L (directions K n) f}
  zero_mem' := by
    intro i j
    simp [deg]
  add_mem' := by
    intro f g hf hg i j
    unfold deg
    rw [_root_.map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf i j) (hg i j))
  smul_mem' := by
    intro a f hf i j
    unfold deg
    rw [smul_eq_C_mul, _root_.map_mul, move_C]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hf i j)

theorem const_coeff {I : Type*} (g : Forms (Option I) K) :
    (optionEquivLeft K I g).coeff 0 = restrict K I g := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction g using MvPolynomial.induction_on with
  | C c => simp [restrict]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hf]
    cases i <;> simp [restrict]

theorem divisible {I : Type*} {g : Forms (Option I) K} (he : restrict K I g = 0) :
    X none ∣ g := by
  have hh : Polynomial.X ^ 1 ∣ optionEquivLeft K I g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    rw [show j = 0 by omega, const_coeff, he]
  rw [pow_one] at hh
  simpa using map_dvd (optionEquivLeft K I).symm hh

end Shift

end GraphicCuts

end
end CommutingLifts
