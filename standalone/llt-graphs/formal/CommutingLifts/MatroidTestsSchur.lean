module
public import CommutingLifts.MatroidTestsFrobenius
public import CommutingLifts.BicumulantsYoung

/-!
# Young-projector ranks increase under the common graded embedding
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

universe w p
open Equiv Alternant Bicumulants.Fourier

section
variable {V K : Type*} [Fintype V] [Field K] [CharZero K]
  {A B : Type w} [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
  {n : ℕ} {a : Fin n → ℕ}

theorem grows (ρ : Perm V →* Module.End K A) (τ : Perm V →* Module.End K B)
    (f : A →ₗ[K] B) (hf : Function.Injective f)
    (h : ∀ σ x, τ σ (f x) = f (ρ σ x)) (ha : Antitone a) :
    extract a (Alternant.rank ρ) ≤ extract a (Alternant.rank τ) := by
  by_cases ht : (∑ i, a i) = Fintype.card V
  · obtain ⟨c,_,hc⟩ := young.{w} K V ha ht
    rw [← hc ρ, ← hc τ, Int.ofNat_le]
    have he (x : A) : f (op ρ c x) = op τ c (f x) := by
      simp only [op, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h]
    let g := (f.comp (op ρ c).range.subtype).codRestrict (op τ c).range (by
      rintro ⟨_,x,rfl⟩
      exact ⟨f x,(he x).symm⟩)
    exact LinearMap.finrank_le_finrank_of_injective (f := g) fun _ _ e =>
      Subtype.ext (hf (congrArg Subtype.val e))
  · rw [zero_of_size _ ht,zero_of_size _ ht]

end
open Equiv Matrix Degree Coordinate Grid Stock
namespace Flats

variable {s d : ℕ} {K : Type*} [Field K]
    {V C T : Type*} [Fintype V] [Fintype C] [Fintype T]
    [LinearOrder V] [LinearOrder C] [LinearOrder T]
    {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    [LinearOrder L] [LinearOrder M] [LinearOrder N]
    {R U : Type p} [SemilatticeInf R] [OrderTop R] [SemilatticeInf U] [OrderTop U]
    {g : Grid V C T} (S : Slice K s d) (D : g.Setting s)
    (F : Flats s d R) (G : Flats s d U)
    {A : Stock V L} {B : Stock V M} {Z : Stock V N}
    {P : Matrix B.Word A.Word K} {Q : Matrix Z.Word B.Word K}


variable [Fintype R] [Fintype U] [CharZero K]

theorem schur_le {n : ℕ} {a : Fin n → ℕ} (ha : Antitone a)
    (h : F.Stronger G) (j : ℕ) :
    extract a (Alternant.rank (G.rep S D j)) ≤ extract a (Alternant.rank (F.rep S D j)) :=
  MatroidTests.grows _ _ _ (F.include_injective S D G j h (standard V))
    (F.equivariance S D G j h) ha

end Flats

end MatroidTests

end
end CommutingLifts
