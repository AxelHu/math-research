import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Module

/-!
A supermodular score on finite dimensional subspaces attains its maximum when
positive scores force a uniform rank bound. The ambient space can be infinite
dimensional. No compactness of a Grassmannian is needed.
-/

noncomputable section

namespace DistinctPressure

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A positive maximum with a unique least-rank maximizer. -/
theorem supermodular_rank_max
    (f : Submodule K V → ℝ) (D : ℝ)
    (hbound : ∀ E : Submodule K V, FiniteDimensional K E → f E ≤ D - finrank K E)
    (hmod : ∀ E F : Submodule K V, FiniteDimensional K E → FiniteDimensional K F →
      f E + f F ≤ f (E ⊓ F) + f (E ⊔ F))
    (hpos : ∃ E : Submodule K V, FiniteDimensional K E ∧ 0 < f E) :
    ∃ E : Submodule K V, FiniteDimensional K E ∧ 0 < f E ∧
      (∀ F : Submodule K V, FiniteDimensional K F → f F ≤ f E) ∧
      (∀ F : Submodule K V, FiniteDimensional K F → finrank K F ≤ finrank K E → f F = f E → F = E) := by
  classical
  let S := {x : ℝ | ∃ E : Submodule K V, FiniteDimensional K E ∧ f E = x}
  let M := sSup S
  have hS : BddAbove S := by
    refine ⟨D, ?_⟩
    rintro _ ⟨E, hE, rfl⟩
    exact (hbound E hE).trans (sub_le_self _ (Nat.cast_nonneg _))
  have hM (E : Submodule K V) (hE : FiniteDimensional K E) : f E ≤ M :=
    le_csSup hS ⟨E, hE, rfl⟩
  obtain ⟨E₀, hE₀, h₀⟩ := hpos
  have hMpos := h₀.trans_le (hM E₀ hE₀)
  have hSne : S.Nonempty := ⟨f E₀, E₀, hE₀, rfl⟩
  let P : ℕ → Prop := fun q => ∀ x < M, ∃ E : Submodule K V,
    FiniteDimensional K E ∧ finrank K E ≤ q ∧ x < f E
  have hex : ∃ q, P q := by
    obtain ⟨N, hN⟩ := exists_nat_gt D
    refine ⟨N, fun x hx => ?_⟩
    obtain ⟨_, ⟨E, hE, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup hSne (max_lt hx hMpos)
    obtain ⟨hxE, hpE⟩ := max_lt_iff.mp hlt
    have hdim : (finrank K E : ℝ) < N := by linarith [hbound E hE]
    exact ⟨E, hE, (Nat.cast_lt.mp hdim).le, hxE⟩
  let q := Nat.find hex
  have hq : P q := Nat.find_spec hex
  have hgap : ∃ b < M, ∀ E : Submodule K V, FiniteDimensional K E → finrank K E < q → f E ≤ b := by
    by_contra! h
    obtain ⟨F, _, hlt, _⟩ := h 0 hMpos
    have hqpos : 0 < q := (Nat.zero_le _).trans_lt hlt
    apply Nat.find_min hex (show q - 1 < q by omega)
    intro x hx
    obtain ⟨E, hE, hr, hf⟩ := h x hx
    exact ⟨E, hE, by omega, hf⟩
  obtain ⟨b, hb, hsmall⟩ := hgap
  let z := (b + M) / 2
  have hz : z < M := by dsimp [z]; linarith
  have unique (E F : Submodule K V) (hE : FiniteDimensional K E)
      (hF : FiniteDimensional K F) (hrE : finrank K E ≤ q) (hrF : finrank K F ≤ q)
      (he : z < f E) (hf : z < f F) : F = E := by
    have hsup : FiniteDimensional K (E ⊔ F : Submodule K V) := inferInstance
    have hinf : FiniteDimensional K (E ⊓ F : Submodule K V) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have hdim : q ≤ finrank K (E ⊓ F : Submodule K V) := by
      by_contra! h
      have hb' := hsmall (E ⊓ F) hinf h
      dsimp only [z] at he hf
      linarith [hmod E F hE hF, hM (E ⊔ F) hsup]
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right (hrF.trans hdim)).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (hrE.trans hdim))
  obtain ⟨E, hE, hrE, he⟩ := hq z hz
  have hmax : M ≤ f E := by
    by_contra! h
    obtain ⟨F, hF, hrF, hf⟩ := hq _ h
    exact hf.ne (congrArg f (unique E F hE hF hrE hrF he (he.trans hf)).symm)
  refine ⟨E, hE, hMpos.trans_le hmax, fun F hF => (hM F hF).trans hmax, ?_⟩
  intro F hF hr hf
  exact unique E F hE hF hrE (hr.trans hrE) he (hf.symm ▸ he)

end DistinctPressure
