module
public import CommutingLifts.GeneratedAlgebra

/-!
# Ideal membership over the original coefficient ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X Y Z : Matrix ι ι R} {I : Ideal R}

theorem commute_quotient (h : ∀ i j, (X * Y - Y * X) i j ∈ I) :
    Commute ((Ideal.Quotient.mk I).mapMatrix X) ((Ideal.Quotient.mk I).mapMatrix Y) := by
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  ext i j
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (h i j)

private theorem word_image {S : Type*} [CommRing S] (g : R →+* S) {U : Matrix ι ι R}
    (hu : U ∈ Submonoid.closure ({X,Y,Z} : Set (Matrix ι ι R))) :
    g.mapMatrix U ∈ Submonoid.closure
      ({g.mapMatrix X,g.mapMatrix Y,g.mapMatrix Z} : Set (Matrix ι ι S)) := by
  induction hu using Submonoid.closure_induction_left with
  | one => rw [map_one]; exact Submonoid.one_mem _
  | mul_left A ha _ _ ih =>
    rw [map_mul]
    apply Submonoid.mul_mem _ _ ih
    apply Submonoid.subset_closure
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl <;> simp

/-- The scheme-theoretic form. The ideal containing the commutator entries
can be any ideal, with no radical hypothesis. -/
theorem commutator_ideal
    (hY : ∀ i j, (X * Y - Y * X) i j ∈ I)
    (hZ : ∀ i j, (X * Z - Z * X) i j ∈ I)
    (h : ∀ i j, (Y * Z - Z * Y) i j ∈ I)
    {m : ℕ} (hm : Fintype.card ι < m)
    (V : Fin m → Matrix ι ι R) (hv : ∀ j, V j ∈ Algebra.adjoin R ({X,Y,Z} : Set (Matrix ι ι R)))
    (f : Fin m → (Matrix ι ι R →ₗ[R] R)) :
    (Matrix.of fun i j => f i (V j)).det ∈ I := by
  have hs (j : Fin m) : V j ∈ Submodule.span R
      (Submonoid.closure ({X,Y,Z} : Set (Matrix ι ι R)) : Set (Matrix ι ι R)) := by
    rw [← Algebra.adjoin_eq_span]
    exact hv j
  apply extend_cols (LinearMap.pi f) _ V hs
  intro W hw
  apply dual_rows W _ f
  intro u v
  let π := Ideal.Quotient.mk I
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
  change (columns u v fun j => π.mapMatrix (W j)).det = 0
  choose a b c hh using fun j => order_three (commute_quotient hY) (commute_quotient hZ)
    (commute_quotient h) (word_image π (hw j))
  rw [funext hh]
  exact triple (commute_quotient hY) (commute_quotient hZ) (commute_quotient h) hm u v a b c

end Plane

end
end CommutingLifts
