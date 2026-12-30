module

public import PriceRecordUnitary.Link

/-! Absorb a common target phase in one whole-word gate. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

variable {J A B C D : Type*} [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {R : A → A → J → C} {S : B → B → J → D}
  {f : A → A → UnitAddCircle} {g : B → B → UnitAddCircle}
  {U V : Gate A B} {M N : J → Gate C D}

theorem complex_unit {c : ℂ} (hc : ‖c‖ = 1) : star c * c = 1 := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
  simp

def Gate.rephase (U : Gate A B) (c : ℂ) (hc : ‖c‖ = 1) : Gate A B where
  M := star c • U.M
  col := by
    rw [Matrix.conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,U.col,
      smul_smul,mul_comm c,complex_unit hc,one_smul]
  row := by
    rw [Matrix.conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,U.row,
      smul_smul,complex_unit hc,one_smul]

def Projective (R : A → A → J → C) (S : B → B → J → D)
    (f : A → A → UnitAddCircle) (g : B → B → UnitAddCircle) : Prop :=
  ∃ (U V : Gate A B) (M N : J → Gate C D) (c : ℂ), ‖c‖ = 1 ∧
    ∀ p q, U.M * ((Fintype.card A : ℂ)⁻¹ • input R f M N p q) * V.Mᵀ =
      c • ((Fintype.card B : ℂ)⁻¹ • output S g p q)

theorem projective_iff :
    Projective R S f g ↔ ∃ (U V : Gate A B) (M N : J → Gate C D), NormalMaps R S f g U V M N := by
  constructor
  · rintro ⟨U,V,M,N,c,hc,h⟩
    refine ⟨U.rephase c hc,V,M,N,fun p q => ?_⟩
    change (star c • U.M) * ((Fintype.card A : ℂ)⁻¹ • input R f M N p q) * V.Mᵀ = _
    rw [Matrix.smul_mul,Matrix.smul_mul,h p q,smul_smul,complex_unit hc,one_smul]
  · rintro ⟨U,V,M,N,h⟩
    exact ⟨U,V,M,N,1,norm_one,fun p q => by rw [one_smul,h p q]⟩

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  {X Y : Type u} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] {L : J → I → K}

variable [Fintype X] [Fintype Y] [DecidableEq I] [Nonempty J]
  {f : Phase I X} {g : Phase I Y}

theorem projective_iff_bilateral (n : Normalized L) :
    Projective (letters L) (letters L) (phase f) (phase g) ↔
      ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : Module.End K X),
        Bilateral L f (affine g Q.toLinearMap b) A :=
  projective_iff.trans (lu_iff_bilateral n)

end PhasePrices.RecordUnitary
