module

public import CommutingLifts.CumulantsVirtualAdd

/-!
# Positivity of a norm-one virtual representation with a positive test
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Virtual

open Module

variable {K G A B D Z M : Type*} [Field K] [Group G]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup D] [Module K D] [AddCommGroup M] [Module K M]
    [AddCommGroup Z] [Module K Z]


variable (ρ : G →* Module.End K A) (τ : G →* Module.End K B)
    (ν : G →* Module.End K D) (ζ : G →* Module.End K Z) (μ : G →* Module.End K M)

variable [FiniteDimensional K A] [FiniteDimensional K B]

section Cancellation

variable {ρ τ ν} [FiniteDimensional K D] (S : Split ρ ν) (T : Split τ ν)

theorem cancel_source [FiniteDimensional K M] :
    pairing ρ μ - pairing τ μ = pairing S.rest μ - pairing T.rest μ := by
  rw [S.add_source μ,T.add_source μ]
  omega

theorem cancel_target [FiniteDimensional K M] :
    pairing μ ρ - pairing μ τ = pairing μ S.rest - pairing μ T.rest := by
  rw [S.add_target μ,T.add_target μ]
  omega

theorem cancel_norm :
    pairing ρ ρ - pairing ρ τ - pairing τ ρ + pairing τ τ =
    pairing S.rest S.rest - pairing S.rest T.rest -
      pairing T.rest S.rest + pairing T.rest T.rest := by
  have := cancel_source ρ S T
  have := cancel_source τ S T
  have := cancel_target S.rest S T
  have := cancel_target T.rest S T
  omega

end Cancellation

/-- No character table or splitting-field hypothesis is needed. A nonzero
intertwiner gives a common summand by averaging. After cancelling it from
both sides, induction strictly decreases the dimension of the first space.
When no such map remains, the norm forces one side to vanish and the
positive test selects the sign. -/
theorem virtual_positive {A B : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [FiniteDimensional K A] [FiniteDimensional K B]
    [Fintype G] [CharZero K] [FiniteDimensional K Z] [FiniteDimensional K M]
    (ρ : G →* Module.End K A) (τ : G →* Module.End K B)
    (ζ : G →* Module.End K Z) (μ : G →* Module.End K M)
    (hn : pairing ρ ρ - pairing ρ τ - pairing τ ρ + pairing τ τ = 1)
    (ht : 0 < pairing ρ ζ - pairing τ ζ) :
    0 ≤ pairing ρ μ - pairing τ μ := by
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
    rw [cancel_source μ S T]
    exact virtual_positive S.rest T.rest ζ μ hn ht
  · have h' : ¬0 < pairing τ ρ := fun h₁ => h (reverse_pos h₁)
    have hx := pairing_nonneg τ ζ
    have hy := self_pos (show 0 < pairing ρ ζ by omega)
    have hz := pairing_nonneg τ τ
    have h₀ : pairing τ τ = 0 := by omega
    rw [zero_source (τ := μ) h₀,sub_zero]
    exact pairing_nonneg _ _
termination_by finrank K A
decreasing_by exact hs

end Virtual
end Cumulants

end
end CommutingLifts
