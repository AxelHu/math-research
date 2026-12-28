module
public import CommutingLifts.CollisionsNormOne

/-!
# Numerical Schur multiplicities and actual common summands
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Virtual Cumulants.Alternant Module Equiv Finset
open scoped Classical
namespace Types

variable {V K A B M Z : Type*} [Fintype V] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M] [AddCommGroup Z] [Module K Z]
    [Module.Finite K A] [Module.Finite K B] [Module.Finite K M] [Module.Finite K Z]
    {ρ : Perm V →* Module.End K A} {τ : Perm V →* Module.End K B}
    {μ : Perm V →* Module.End K M} {ζ : Perm V →* Module.End K Z}
    {n : ℕ} {a : Fin n → ℕ}


/-- Multiplicity measured directly by the alternating Young ranks. -/
def score (ρ : Perm V →* Module.End K A) (a : Fin n → ℕ) :=
  extract a (Alternant.rank ρ)

theorem split_score (S : Virtual.Split ρ τ) (a : Fin n → ℕ) :
    score ρ a = score τ a + score S.rest a := by
  rw [score,score,score,young_formula,young_formula,young_formula,
    S.add_target,S.add_target]
  omega

variable [CharZero K]

theorem positive (ρ : Perm V →* Module.End K A) (ha : Antitone a) :
    0 ≤ score ρ a := Alternant.schur ρ ha

theorem component (ha : Antitone a) (hρ : 0 < score ρ a) (hτ : 0 < score τ a) :
    0 < pairing ρ τ := by
  by_cases h : ∑ i, a i = Fintype.card V
  · have hp := pair_delta K ha h pos
    have hn := pair_delta K ha h neg
    rw [ite_eq_left (show pos (1 : Perm (Fin n)) from sign_one)] at hp
    rw [ite_eq_right (show ¬neg (1 : Perm (Fin n)) from fun e => e sign_one)] at hn
    rw [score,young_formula] at hρ hτ
    exact virtual_common ((action V a pos).perm K) ((action V a neg).perm K) ρ τ
      (by omega) hρ hτ
  · rw [score,zero_of_size _ h] at hρ
    exact (lt_irrefl _ hρ).elim

theorem summand (S : Virtual.Split ρ τ) (ha : Antitone a) :
    score τ a ≤ score ρ a := by
  rw [split_score S]
  exact le_add_of_nonneg_right (positive S.rest ha)

theorem embedding {f : A →ₗ[K] B} (hf : f ∈ hom ρ τ) (hi : Function.Injective f)
    (ha : Antitone a) : score ρ a ≤ score τ a := by
  obtain ⟨j,hj,e⟩ := splitting hf
  exact summand (Virtual.Split.mk j f hj hf (fun x => hi (e x))) ha

theorem quotient {f : A →ₗ[K] B} (hf : f ∈ hom ρ τ) (hs : Function.Surjective f)
    (ha : Antitone a) : score τ a ≤ score ρ a := by
  obtain ⟨j,hj,e⟩ := splitting hf
  have h (y : B) : f (j y) = y := by
    obtain ⟨x,rfl⟩ := hs y
    exact e x
  exact summand (Virtual.Split.mk f j hf hj h) ha

theorem equivalent {f : A →ₗ[K] B} (hf : f ∈ hom ρ τ) (hb : Function.Bijective f)
    (ha : Antitone a) : score ρ a = score τ a :=
  le_antisymm (embedding hf hb.1 ha) (quotient hf hb.2 ha)

end Types

end Collisions

end
end CommutingLifts
