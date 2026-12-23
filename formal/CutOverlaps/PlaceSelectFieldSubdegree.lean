import CutOverlaps.PlaceSelectFieldInfinity

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Polynomial

theorem infinity_ring {R : Type} [CommRing R] [IsDomain R] [Countable R]
    (u : R[X] →+* ℂ) (hu : Function.Injective u) :
    ∃ a : AbsoluteValue ℂ ℝ, IsNonarchimedean a ∧
      ∀ p : R[X], p ≠ 0 → a (u p) = 2 ^ p.natDegree := by
  letI := count_poly R
  let K := FractionRing R
  let j := algebraMap R K
  have inj : Function.Injective j := IsFractionRing.injective R K
  let v := (algebraMap K[X] (RatFunc K)).comp (mapRingHom j)
  have iv : Function.Injective v := (IsFractionRing.injective K[X] (RatFunc K)).comp
    (Polynomial.map_injective j inj)
  have many : ∃ x, 1 < degree K x := by
    refine ⟨algebraMap K[X] (RatFunc K) X,?_⟩
    rw [degree_of_poly K X_ne_zero]
    simp
  obtain ⟨a,h,eq⟩ := transport_value (degree K) (size_ultra K) many u v hu iv
  refine ⟨a,h,?_⟩
  intro p n
  rw [eq]
  exact (degree_of_poly K ((Polynomial.map_eq_zero_iff inj).not.mpr n)).trans
    (by rw [natDegree_map_eq_of_injective inj])

end CutOverlaps.PlaceSelect.FieldTools
