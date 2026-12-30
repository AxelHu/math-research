module
public import CommutingLifts.SelectionFactors

/-!
# Coefficient arrays and the two-point test
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

variable {R : Type*} [CommRing R]

/-- A tuple of polynomials indexed first by x-exponent, then by selection.
The y-variables are the indeterminates of the value ring. -/
abbrev Table (n l : ℕ) (R : Type*) [CommRing R] :=
  Powers n → Word n l → YPoly n R

structure Graded (d e : ℕ) (T : Table n l R) : Prop where
  vanish : ∀ x w, weight x ≠ d → T x w = 0
  homogeneous : ∀ x w, (T x w).IsHomogeneous e

instance mergeDecidable (x y : Powers n) (i j : Fin n) : Decidable (Merge x y i j) :=
  Classical.propDecidable _

def collapse (d : ℕ) (T : Table n l R) (x : Powers n) (w : Word n l) (i j : Fin n) :=
  ∑ y ∈ (compositions n d).filter (fun y => Merge x y i j), rename (fuse i j) (T y w)

def Compatible (d : ℕ) (T : Table n l R) : Prop :=
  ∀ x w i j, i ≠ j → collapse d T x w i j = collapse d T x (flipWord w i j) i j

theorem Compatible.add {T U : Table n l R} (h : Compatible d T) (h' : Compatible d U) :
    Compatible d (T + U) := by
  intro x w i j hij
  have he (v : Word n l) : collapse d (T+U) x v i j =
      collapse d T x v i j + collapse d U x v i j := by
    simp only [collapse, Pi.add_apply, map_add, sum_add_distrib]
  rw [he, he, h x w i j hij, h' x w i j hij]

theorem Compatible.sub {T U : Table n l R} (h : Compatible d T) (h' : Compatible d U) :
    Compatible d (T - U) := by
  intro x w i j hij
  have he (v : Word n l) : collapse d (T-U) x v i j =
      collapse d T x v i j - collapse d U x v i j := by
    simp only [collapse, Pi.sub_apply, map_sub, sum_sub_distrib]
  rw [he, he, h x w i j hij, h' x w i j hij]

theorem Graded.sub {T U : Table n l R} (h : Graded d e T) (h' : Graded d e U) :
    Graded d e (T - U) := by
  constructor
  · intro x w hx
    simp [h.vanish x w hx, h'.vanish x w hx]
  · intro x w
    exact (h.homogeneous x w).sub (h'.homogeneous x w)

def EarlierZero (T : Table n l R) (x : Powers n) (w : Word n l) : Prop :=
  ∀ y v, level x w < level y v → T y v = 0

theorem leading_zero {T : Table n l R} {x : Powers n} {w : Word n l} (hx : weight x = d)
    (hc : Compatible d T) (hz : EarlierZero T x w) {i j : Fin n} (he : edge x w i j) :
    rename (fuse i j) (T x w) = 0 := by
  have hij : i ≠ j := by rintro rfl; exact (lt_irrefl _ he.1)
  have h (v : Word n l) : collapse d T x v i j = rename (fuse i j) (T x v) := by
    apply Finset.sum_eq_single x
    · intro y hy hne
      rw [hz y v (edge_earlier he (mem_filter.mp hy).2 hne.symm v), map_zero]
    · intro h
      exact (h (mem_filter.mpr ⟨mem_compositions.mpr hx, Merge.refl ..⟩)).elim
  rw [← h, hc x w i j hij, h, hz _ _ (edge_flipped he), map_zero]

/-- One of the distinguished y-monomials detects any first nonzero entry. -/
theorem leading_probe [IsDomain R] {T : Table n l R} {x : Powers n} {w : Word n l}
    (hg : Graded d e T) (hc : Compatible d T) (hz : EarlierZero T x w) (hp : T x w ≠ 0) :
    ∃ m : YExp n, score x w + Finsupp.degree m = e ∧ (T x w).coeff (root x w + m) ≠ 0 := by
  have hx := Classical.byContradiction fun h => hp (hg.vanish x w h)
  obtain ⟨m, hm⟩ := forced_monomial (hits x w) (by exact Subset.rfl) (T x w) hp
    (fun _ h => leading_zero hx hc hz (mem_filter.mp h).2)
  have hco := (MonomialOrder.coeff_degree_ne_zero_iff (m := lexY n)).mpr hp
  change (lexY n).degree (T x w) = root x w + m at hm
  rw [hm] at hco
  refine ⟨m, ?_, hco⟩
  have hd : Finsupp.degree (root x w + m) = e :=
    Classical.byContradiction fun h => hco ((hg.homogeneous x w).coeff_eq_zero h)
  rwa [map_add, root_degree] at hd

end Plane

end
end CommutingLifts
