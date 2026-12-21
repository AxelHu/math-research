import CutOverlaps.EliminationBox

/-! The subspace of multiples of a polynomial in a fixed
cube. Coordinate degrees add on nonzero products. -/

noncomputable section
open MvPolynomial Module
namespace CutOverlaps.Elimination

variable {p q u : Poly} {n : ℕ}

def allowance (p : Poly) (n : ℕ) :=
  box (n-degreeOf 0 p) (n-degreeOf 1 p) (n-degreeOf 2 p)

def multiples (p : Poly) (n : ℕ) : Submodule ℂ Poly :=
  (allowance p n).map (LinearMap.mul ℂ Poly p)

instance allowance_finite (p : Poly) (n : ℕ) : Module.Finite ℂ (allowance p n) := by
  unfold allowance
  infer_instance

instance multiples_finite (p : Poly) (n : ℕ) : Module.Finite ℂ (multiples p n) := by
  unfold multiples
  infer_instance

theorem multiplicity (hp : p ≠ 0) (n : ℕ) :
    finrank ℂ (multiples p n) =
      (n-degreeOf 0 p+1)*(n-degreeOf 1 p+1)*(n-degreeOf 2 p+1) := by
  have inj : Function.Injective (LinearMap.mul ℂ Poly p) :=
    fun _ _ h => mul_left_cancel₀ hp h
  rw [multiples,←(Submodule.equivMapOfInjective _ inj (allowance p n)).finrank_eq,
    allowance,volume]

theorem divides (h : u ∈ multiples p n) : p ∣ u := by
  obtain ⟨v,_,eq⟩ := h
  exact ⟨v,eq.symm⟩

theorem filled (h : ∀ i, degreeOf i p ≤ n) : multiples p n ≤ box n n n := by
  rintro _ ⟨q,hq,rfl⟩
  change p*q ∈ box n n n
  have one (i) (hi : degreeOf i q ≤ n-degreeOf i p) : degreeOf i (p*q) ≤ n :=
    (degreeOf_mul_le i _ _).trans (by have := h i; omega)
  obtain ⟨x,y,z⟩ := inside.mp hq
  exact inside.mpr ⟨one _ x,one _ y,one _ z⟩

theorem fit (h : p ∣ u) (size : u ∈ box n n n) : u ∈ multiples p n := by
  by_cases zero : u = 0
  · rw [zero]
    exact Submodule.zero_mem _
  obtain ⟨q,rfl⟩ := h
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp zero
  have one (i) (hi : degreeOf i (p*q) ≤ n) : degreeOf i q ≤ n-degreeOf i p := by
    rw [degreeOf_mul_eq hp hq] at hi
    omega
  obtain ⟨x,y,z⟩ := inside.mp size
  exact ⟨q,inside.mpr ⟨one _ x,one _ y,one _ z⟩,rfl⟩

theorem overlap (h : IsRelPrime p q) (small : ∀ i, degreeOf i p ≤ n) :
    multiples p n ⊓ multiples q n ≤ multiples (p*q) n := by
  intro u hu
  exact fit (h.mul_dvd (divides hu.1) (divides hu.2)) (filled small hu.1)

end CutOverlaps.Elimination
