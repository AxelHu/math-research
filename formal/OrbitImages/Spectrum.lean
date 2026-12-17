import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Field.Rat

/-!
# Finite certificates and countable spectra

The Noetherian argument takes place in the polynomial ring before
specializing the parameters.  In particular the finite certificates
may be chosen from the original (possibly infinite) test family.
-/

namespace OrbitImages
open Submodule
variable {R S : Type*} [CommRing R] [CommRing S]
variable {X : Type*} {L : Type*} [PartialOrder L]

/-- Some finite list of successful tests forces every success at the
reference point.  No restriction on the size of the list of candidates. -/
theorem finite_tests [IsNoetherianRing R] (f : R →+* S) (A : Set R) :
    ∃ J : Finset R, (↑J : Set R) ⊆ A ∧ (∀ p ∈ J, f p = 0) ∧
      ∀ g : R →+* S, (∀ p ∈ J, g p = 0) → ∀ p ∈ A, f p = 0 → g p = 0 := by
  let Z := {p | p ∈ A ∧ f p = 0}
  obtain ⟨J,hJ,hspan⟩ := (fg_span_iff_fg_span_finset_subset (R:=R) Z).mp
    (IsNoetherian.noetherian _)
  refine ⟨J, fun _ hp => (hJ hp).1, fun _ hp => (hJ hp).2, ?_⟩
  intro g hg p hp hz
  have h : span R Z ≤ RingHom.ker g := by
    rw [hspan]
    exact span_le.mpr fun _ hk => RingHom.mem_ker.mpr (hg _ hk)
  exact RingHom.mem_ker.mp (h (subset_span (show p ∈ Z from ⟨hp,hz⟩)))

/-- The algebraic-specialization hypothesis is separate from the
Noetherian deduction; it is established analytically in the paper. -/
def Specializes (lab : X → R →+* S) (A : Set R) (score : X → L) : Prop :=
  ∀ x y, (∀ p ∈ A, lab x p = 0 → lab y p = 0) → score y ≤ score x

theorem Specializes.certificate [IsNoetherianRing R]
    {lab : X → R →+* S} {A : Set R} {score : X → L}
    (h : Specializes lab A score) :
    ∃ J : X → Finset R, ∀ x, (↑(J x) : Set R) ⊆ A ∧ (∀ p ∈ J x, lab x p = 0) ∧
      ∀ y, (∀ p ∈ J x, lab y p = 0) → score y ≤ score x := by
  choose J hJ using fun x => finite_tests (lab x) A
  exact ⟨J,fun x => ⟨(hJ x).1,(hJ x).2.1,fun y hy =>
    h x y ((hJ x).2.2 _ hy)⟩⟩

theorem Specializes.sublevel [IsNoetherianRing R] [Countable R]
    {lab : X → R →+* S} {A : Set R} {score : X → L}
    (h : Specializes lab A score) (s : L) :
    ∃ Z : Set (Finset R), Z.Countable ∧
      (∀ J ∈ Z, (↑J : Set R) ⊆ A) ∧
      {x | score x ≤ s} = ⋃ J ∈ Z, {x | ∀ p ∈ J, lab x p = 0} := by
  obtain ⟨J,hJ⟩ := h.certificate
  refine ⟨J '' {x | score x ≤ s}, Set.to_countable _, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact (hJ x).1
  · ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_image]
    constructor
    · exact fun hx => ⟨J x,⟨x,hx,rfl⟩,(hJ x).2.1⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
      exact ((hJ y).2.2 x hx).trans hy

theorem Specializes.spectrum [IsNoetherianRing R] [Countable R]
    {lab : X → R →+* S} {A : Set R} {score : X → L}
    (h : Specializes lab A score) : (Set.range score).Countable := by
  obtain ⟨J,hJ⟩ := h.certificate
  choose rep hrep using fun v : Set.range score => v.property
  have same {x y} (ht : J x = J y) : score y ≤ score x :=
    (hJ x).2.2 y (ht.symm ▸ (hJ y).2.1)
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := fun v => J (rep v))
  intro x y hxy
  apply Subtype.ext
  rw [← hrep x, ← hrep y]
  exact le_antisymm (same (Eq.symm hxy)) (same hxy)

/-- Concrete input ring for rational polynomial tests on any finite
parameter list, and evaluations into any commutative ring. -/
theorem polynomial_conclusions {T : Type*} [Finite T]
    (c : ℚ →+* S) (v : X → T → S) (A : Set (MvPolynomial T ℚ)) (score : X → L)
    (h : Specializes (fun x => MvPolynomial.eval₂Hom c (v x)) A score) :
    (Set.range score).Countable ∧
    ∀ s : L, ∃ Z : Set (Finset (MvPolynomial T ℚ)), Z.Countable ∧
      (∀ J ∈ Z, (↑J : Set (MvPolynomial T ℚ)) ⊆ A) ∧
      {x | score x ≤ s} = ⋃ J ∈ Z, {x | ∀ p ∈ J, MvPolynomial.eval₂ c (v x) p = 0} := by
  haveI : Countable (MvPolynomial T ℚ) := by
    change Countable ((T →₀ ℕ) →₀ ℚ)
    infer_instance
  exact ⟨h.spectrum, h.sublevel⟩

end OrbitImages
