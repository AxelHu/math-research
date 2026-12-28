module
public import CommutingLifts.CumulantsSchur

/-!
# Norm-one sources detect a common direct summand
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Virtual Module Equiv Finset
open scoped Classical
namespace Types

variable {K G A B D Z M : Type*} [Field K] [Group G]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup D] [Module K D] [AddCommGroup M] [Module K M]
    [AddCommGroup Z] [Module K Z]
    [Module.Finite K A] [Module.Finite K B] [Module.Finite K D]
    [Module.Finite K M] [Module.Finite K Z]
    {ρ : G →* Module.End K A} {τ : G →* Module.End K B}
    {ν : G →* Module.End K D} {ζ : G →* Module.End K Z} {μ : G →* Module.End K M}


theorem nonzero [Nontrivial A] (ρ : G →* Module.End K A) :
    0 < pairing ρ ρ := by
  apply pairing_pos (id_mem ρ)
  intro h
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  exact hx (DFunLike.congr_fun h x)

theorem trivial (h : pairing ρ ρ = 0) : Subsingleton A := by
  by_contra! hn
  exact (nonzero ρ).ne' h

variable [Fintype G] [CharZero K]

omit [Module.Finite K B] in
/-- Endomorphism dimension one forces every nonzero outgoing
intertwiner to be injective. -/
theorem simple (h : pairing ρ ρ = 1)
    {f : A →ₗ[K] B} (hf : f ∈ hom ρ τ) (hne : f ≠ 0) : Function.Injective f := by
  obtain ⟨j,hj,e⟩ := splitting hf
  let S := domain hf hj e
  have : Nontrivial f.range := Submodule.nontrivial_iff_ne_bot.mpr
    (mt LinearMap.range_eq_bot.mp hne)
  have h₁ := nonzero (image hf)
  have h₂ := S.add_target ρ
  have h₃ := S.add_source (image hf)
  have h₄ := S.add_source S.rest
  have h₅ := pairing_nonneg S.rest (image hf)
  have h₆ := pairing_nonneg (image hf) S.rest
  have h₇ := pairing_nonneg S.rest S.rest
  have hz : pairing S.rest S.rest = 0 := by omega
  have := trivial hz
  intro x y hxy
  have hx : S.p x = S.p y := Subtype.ext hxy
  rw [← S.recover x,← S.recover y,hx,Subsingleton.elim (S.q x) (S.q y)]

theorem common (h : pairing ρ ρ = 1) (ha : 0 < pairing ρ μ)
    (hb : 0 < pairing ρ ν) : 0 < pairing μ ν := by
  obtain ⟨f,hf,hne⟩ := exists_nonzero (reverse_pos ha)
  obtain ⟨g,hg,hne'⟩ := exists_nonzero hb
  apply pairing_pos (comp_mem hg hf)
  intro e
  apply hne
  ext x
  exact (simple h hg hne') ((show g (f x) = 0 from DFunLike.congr_fun e x).trans
    (map_zero g).symm)

/-- Eliminate common summands from the positive and negative terms.
Two targets seen by the same norm-one test share a summand. -/
theorem virtual_common {A B : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [Module.Finite K A] [Module.Finite K B]
    (ρ : G →* Module.End K A) (τ : G →* Module.End K B)
    (μ : G →* Module.End K M) (ν : G →* Module.End K D)
    (hn : pairing ρ ρ - pairing ρ τ - pairing τ ρ + pairing τ τ = 1)
    (ha : 0 < pairing ρ μ - pairing τ μ)
    (hb : 0 < pairing ρ ν - pairing τ ν) : 0 < pairing μ ν := by
  by_cases h : 0 < pairing ρ τ
  · obtain ⟨f,hf,hne⟩ := exists_nonzero h
    obtain ⟨j,hj,e⟩ := splitting hf
    let S := domain hf hj e
    let Q := codomain hf hj e
    have : Nontrivial f.range := Submodule.nontrivial_iff_ne_bot.mpr
      (mt LinearMap.range_eq_bot.mp hne)
    have hs := S.decrease
    rw [cancel_norm S Q] at hn
    rw [cancel_source μ S Q] at ha
    rw [cancel_source ν S Q] at hb
    exact virtual_common S.rest Q.rest μ ν hn ha hb
  · have ho : ¬ 0 < pairing τ ρ := fun hx => h (reverse_pos hx)
    have := pairing_nonneg τ μ
    have h₁ := pairing_nonneg τ ν
    have h₂ := self_pos (show 0 < pairing ρ μ by omega)
    have h₃ := pairing_nonneg τ τ
    exact common (ρ := ρ) (by omega) (by omega) (by omega)
termination_by finrank K A
decreasing_by exact hs

end Types

end Collisions

end
end CommutingLifts
