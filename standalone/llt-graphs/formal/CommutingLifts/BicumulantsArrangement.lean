module
public import CommutingLifts.BicumulantsFrame
public import CommutingLifts.BicumulantsPositive

/-!
# Specialization of changes of basis on a partition lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions

structure Arrangement {B I K : Type*} [Fintype I] [Field K] [Fintype B]
    (T : Filtered B I K) (G R : Type*) [CommRing R] (s : ℕ) where
  stage : Part s → Frame T G R
  refine : ∀ {p q}, p ≤ q → (stage p).D.Refines (stage q).D

namespace Arrangement
open Equiv Matrix Restrictions Coordinate
variable {B I K G R : Type*} [Fintype I] [Field K] [Fintype B]
  [CommRing R] [IsDomain R] [Algebra K R] {T : Filtered B I K}
  {s : ℕ} (Z : Arrangement T G R s) (φ : R →ₐ[K] Pol K s)

def step (p q : Part s) (h : p ≤ q) : Matrix I I (Pol K s) :=
  φ.toRingHom.mapMatrix ((Z.stage p).change (Z.stage q) (Z.refine h))

theorem compose (p q r : Part s) (h : p ≤ q) (k : q ≤ r) :
    Z.step φ p q h * Z.step φ q r k = Z.step φ p r (h.trans k) := by
  rw [step,step,step,← map_mul,Frame.compose _ _ _ _ _ (Z.refine (h.trans k))]

def GoodAt (p q : Part s) (P : Set (Pol K s)) : Prop :=
  ∃ a : R, (Z.stage q).D.denom = a * (Z.stage p).D.denom ∧ φ a ∉ P

theorem backwards (p q : Part s) (h : p ≤ q) (P : Set (Pol K s))
    (hg : Z.GoodAt φ p q P) :
    ∃ t : Pol K s, t ∉ P ∧ ∃ M, Z.step φ p q h * M = t • (1 : Matrix I I (Pol K s)) := by
  obtain ⟨a,ha,hp⟩ := hg
  obtain ⟨M,hm,_⟩ := (Z.stage p).reverse (Z.stage q) (Z.refine h) ha
  refine ⟨φ a,hp,φ.toRingHom.mapMatrix M,?_⟩
  rw [step,← map_mul,hm]
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,
    Matrix.smul_apply,smul_eq_mul]
  simp [Matrix.one_apply]

def Generic := ∀ q, Z.GoodAt φ ⊥ q {0}

def cover (hg : Z.Generic φ) : Cover K s I where
  eval q := Z.step φ ⊥ q bot_le
  inj q := by
    obtain ⟨a,ha,M,hm⟩ := Z.backwards φ ⊥ q bot_le _ (hg q)
    exact Square.cancel_vector (Square.nonzero (show a ≠ 0 from ha) hm
      (by rw [det_one]; exact isUnit_one)).1
  refine p q h x := by
    refine ⟨Z.step φ p q h *ᵥ x,?_⟩
    rw [mulVec_mulVec,Z.compose]

open MvPolynomial
attribute [local instance] ChainWeight.partType

/-- Every prime off the origin admits a proper cut whose newly separated
coordinate differences stay outside the prime, in every partition. -/
def Cuts : Prop :=
  ∀ P : Ideal (Pol K s), P.IsPrime → ∀ i : Fin s, X i ∉ P →
    ∃ η : Part s, η ≠ ⊤ ∧ ∀ q, Z.GoodAt φ (q ⊓ η) q P

theorem away (hg : Z.Generic φ) (h : Z.Cuts φ) : (Z.cover φ hg).Away := by
  intro P hp i hi
  obtain ⟨η,hη,hcut⟩ := h P hp i hi
  choose a ha hm using fun q =>
    Z.backwards φ (q ⊓ η) q inf_le_left P (hcut q)
  have hu : (∏ q, a q) ∈ P.primeCompl :=
    P.primeCompl.prod_mem fun q _ => ha q
  refine ⟨η,hη,∏ q, a q,hu,?_⟩
  rintro q _ ⟨x,rfl⟩
  obtain ⟨M,hM⟩ := hm q
  obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem a (mem_univ q)
  change I → Pol K s at x
  refine ⟨b • (M *ᵥ x),?_⟩
  change Z.step φ ⊥ q bot_le *ᵥ (b • (M *ᵥ x)) =
    (∏ p, a p) • (Z.step φ ⊥ (q ⊓ η) bot_le *ᵥ x)
  rw [mulVec_smul,mulVec_mulVec,← Z.compose φ ⊥ (q ⊓ η) q bot_le inf_le_left,
    Matrix.mul_assoc,hM,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mulVec,
    hb,mul_comm (a q),mul_smul]

end Arrangement

end Bicumulants

end
end CommutingLifts
