import ResonantClocks.LabelKernels

/-! The quotient key records the entire map. Equality of fibers gives
equality of natural-log Shannon entropies for the original finite laws. -/
noncomputable section
namespace ResonantClocks.LabelTests
open PadicOverlap Filter Topology

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (H : Set (Y →ₗ[ℝ] Y))

theorem same_entropy {W X B : Type*} [Fintype W] (A : W → X → Y)
    (μ : Law W) (tag : W → B) {U V : Submodule ℝ Y}
    (h : ∀ w v, U.mkQ ∘ A w = U.mkQ ∘ A v ↔ V.mkQ ∘ A w = V.mkQ ∘ A v) :
    μ.H (fun w => (U.mkQ ∘ A w,tag w)) = μ.H (fun w => (V.mkQ ∘ A w,tag w)) := by
  apply μ.H_congr
  intro w v
  simp only [Prod.mk.injEq,h]

variable {J : Type*} [Fintype J] {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (A : ∀ j n, W j n → X j n → Y) (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)

def level (V : Submodule ℝ Y) (n : ℕ) : ℝ :=
  ∑ j, (μ j n).H (fun w => V.mkQ ∘ A j n w) / time j n

/-- The sum of the class entropy rates, when they exist, satisfies this
condition by finite summation of limits. -/
def HasPrices (h : Submodule ℝ Y → ℝ) : Prop :=
  ∀ V, Stable H V → Tendsto (level A μ time V) atTop (𝓝 (h V))

theorem prices_of_class_limits (h : J → Submodule ℝ Y → ℝ)
    (hl : ∀ j V, Stable H V →
      Tendsto (fun n => (μ j n).H (fun w => V.mkQ ∘ A j n w) / time j n) atTop (𝓝 (h j V))) :
    HasPrices H A μ time (fun V => ∑ j, h j V) := by
  intro V hV
  exact tendsto_finset_sum _ fun j _ => hl j V hV

variable [FiniteDimensional ℝ Y]

/-- The list is independent of the path probabilities, time scales and
all choices in the statement of the limit. -/
theorem level_representatives :
    ∃ S : Set (Submodule ℝ Y), S.Countable ∧ (∀ V ∈ S, Stable H V) ∧
      ∀ V, Stable H V → ∃ U ∈ S, U ≤ V ∧
        ∀ (ν : ∀ j n, Law (W j n)) (t : J → ℕ → ℝ), level A ν t U = level A ν t V := by
  obtain ⟨S,hs,hS,Hrep⟩ := representatives H (J := J × ℕ)
    (W := fun p => W p.1 p.2) (X := fun p => X p.1 p.2) (fun p => A p.1 p.2)
  refine ⟨S,hs,hS,?_⟩
  intro V hV
  obtain ⟨U,hU,hu,he⟩ := Hrep V hV
  refine ⟨U,hU,hu,?_⟩
  intro ν t
  funext n
  apply Finset.sum_congr rfl
  intro j _
  rw [(ν j n).H_congr (key := fun w => U.mkQ ∘ A j n w)
    (tag := fun w => V.mkQ ∘ A j n w) (he (j,n))]

theorem countable_prices {h : Submodule ℝ Y → ℝ} (hl : HasPrices H A μ time h) :
    ∃ S : Set (Submodule ℝ Y), S.Countable ∧ (∀ V ∈ S, Stable H V) ∧
      ∀ V, Stable H V → ∃ U ∈ S, U ≤ V ∧ h U = h V := by
  obtain ⟨S,hs,hS,hr⟩ := level_representatives H A
  refine ⟨S,hs,hS,?_⟩
  intro V hV
  obtain ⟨U,hU,hu,he⟩ := hr V hV
  have hh := hl U (hS U hU)
  rw [he μ time] at hh
  exact ⟨U,hU,hu,tendsto_nhds_unique hh (hl V hV)⟩

end ResonantClocks.LabelTests
