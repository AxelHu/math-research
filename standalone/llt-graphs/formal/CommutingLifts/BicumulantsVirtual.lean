module
public import CommutingLifts.BicumulantsReynolds

/-!
# A single projector for the oriented Young virtual character
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

universe w
open Virtual
namespace Fourier

variable {G K : Type*} [Group G] [Field K]

def regular (K G : Type*) [Field K] [Group G] : G →* Module.End K (G → K) where
  toFun g :=
    { toFun := fun m i => m (g⁻¹ * i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro m
    funext i
    change m ((1 : G)⁻¹ * i) = m i
    rw [inv_one,one_mul]
  map_mul' g h := by
    apply LinearMap.ext
    intro m
    funext i
    change m ((g*h)⁻¹ * i) = m (h⁻¹ * (g⁻¹ * i))
    rw [mul_inv_rev,mul_assoc]

variable [Fintype G]

def Projection (c : G → K) : Prop :=
  op (regular K G) c * op (regular K G) c = op (regular K G) c

/-- The target space lives in an independent universe. The choice of the
group algebra element is made before seeing any target representation. -/
theorem reduce {A B Z : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup Z] [Module K Z] [Module.Finite K A] [Module.Finite K B] [Module.Finite K Z]
    [CharZero K] (ρ : G →* Module.End K A) (τ : G →* Module.End K B)
    (ζ : G →* Module.End K Z)
    (hn : pairing ρ ρ - pairing ρ τ - pairing τ ρ + pairing τ τ = 1)
    (ht : 0 < pairing ρ ζ - pairing τ ζ) :
    ∃ c : G → K, Projection c ∧
      ∀ {M : Type w} [AddCommGroup M] [Module K M] [Module.Finite K M]
        (μ : G →* Module.End K M),
        (finrank K (op μ c).range : ℤ) = pairing ρ μ - pairing τ μ := by
  by_cases h : 0 < pairing ρ τ
  · obtain ⟨f,hf,hne⟩ := exists_nonzero h
    obtain ⟨j,hj,e⟩ := splitting hf
    let S := domain hf hj e
    let T := codomain hf hj e
    have : Nontrivial f.range := Submodule.nontrivial_iff_ne_bot.mpr
      (mt LinearMap.range_eq_bot.mp hne)
    have hs := S.decrease
    rw [cancel_norm S T] at hn
    rw [cancel_source ζ S T] at ht
    obtain ⟨c,hc,hc'⟩ := reduce S.rest T.rest ζ hn ht
    refine ⟨c,hc,?_⟩
    intro M _ _ _ μ
    rw [cancel_source μ S T]
    exact hc' μ
  · have h' : ¬0 < pairing τ ρ := fun h₁ => h (reverse_pos h₁)
    have hx := pairing_nonneg τ ζ
    have hy := self_pos (show 0 < pairing ρ ζ by omega)
    have hz := pairing_nonneg τ τ
    have h₀ : pairing τ τ = 0 := by omega
    obtain ⟨φ,v,hφ⟩ := choose_pair ρ (by omega)
    refine ⟨matrixCoeff ρ φ v,projector ρ (regular K G) hφ,?_⟩
    intro M _ _ _ μ
    rw [zero_source (τ := μ) h₀,sub_zero]
    exact realization ρ μ hφ
termination_by finrank K A
decreasing_by exact hs

end Fourier

end Bicumulants

end
end CommutingLifts
