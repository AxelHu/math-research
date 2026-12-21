import CompactOrbit.OrbitEntropy
import CompactOrbit.FiniteComponents
import CompactOrbit.Criterion

/-!
# The exact table with canonical rates

The normalization is R(Q)/χ in the paper. Existence of the entropy limits
on the component planes follows from the geometry of the linear parts.
-/

noncomputable section
open Filter Topology
namespace CompactOrbit

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {G K : Subgroup (E ≃ₗ[ℝ] E)} {χ : ℝ}

namespace Blocks
variable (b : Blocks I E)

/-- The value is used only where the limit has been proved to exist. -/
def canonicalRate (χ : ℝ) (Q : Submodule ℝ E) : ℝ :=
  limUnder atTop (fun n => b.readEntropy Q n / (n * χ))

theorem readEntropy_bot (n : ℕ) : b.readEntropy ⊥ n = 0 := by
  have hz (f : E → E) : reading ⊥ f = fun _ => 0 := by
    funext x
    change (⊥ : Submodule ℝ E).starProjection (f x) = 0
    rw [Submodule.starProjection_bot]
    rfl
  simp [readEntropy, entropy, pool, hz, b.prob_sum]

@[simp] theorem canonicalRate_bot (χ : ℝ) : b.canonicalRate χ ⊥ = 0 := by
  have h : Tendsto (fun n => b.readEntropy ⊥ n / (n * χ)) atTop (𝓝 (0 : ℝ)) := by
    simp only [b.readEntropy_bot, zero_div]
    exact tendsto_const_nhds
  exact h.limUnder_eq

theorem tendsto_canonicalRate {Q : Submodule ℝ E} (hf : (b.rowOrbit Q).Finite)
    (hχ : 0 < χ) :
    Tendsto (fun n => b.readEntropy Q n / (n * χ)) atTop (𝓝 (b.canonicalRate χ Q)) := by
  obtain ⟨r, hr⟩ := b.orbit_rate hf χ hχ
  have ht := hr Q (b.rowOrbit_self Q)
  unfold canonicalRate
  rw [ht.limUnder_eq]
  exact ht

theorem canonicalRate_eq {P Q : Submodule ℝ E} (hf : (b.rowOrbit Q).Finite)
    (hχ : 0 < χ) (hp : P ∈ b.rowOrbit Q) :
    b.canonicalRate χ P = b.canonicalRate χ Q := by
  obtain ⟨r, hr⟩ := b.orbit_rate hf χ hχ
  exact (hr P hp).limUnder_eq.trans (hr Q (b.rowOrbit_self Q)).limUnder_eq.symm

theorem rates_of_finiteIndex [(G.subgroupOf K).FiniteIndex]
    (hK : b.ScaledBy K) (ho : OrthogonalAction G) (hχ : 0 < χ) :
    Rates G b.prob b.word χ (b.canonicalRate χ) :=
  fun _ hQ => b.tendsto_canonicalRate (b.finite_orbit_of_finiteIndex hK ho hQ) hχ

end Blocks

variable {b : Blocks I E} {F : Submodule ℝ E → ℝ}

/-- No entropy convergence input. The projection estimates are separated
from the exact-map rate calculation. -/
theorem bernoulli_criterion_of_finiteIndex [(G.subgroupOf K).FiniteIndex]
    (hK : b.ScaledBy K) (hg : b.Geometry) (ho : OrthogonalAction G)
    (hχ : 0 < χ) (p : Profile F)
    (hb : OrbitBound G F) (hc : ComponentInf G F (b.canonicalRate χ)) :
    (exactTable G b).Countable ∧
    (∀ Q ∈ exactTable G b, Stable G Q) ∧
    Formula F (b.canonicalRate χ) (exactTable G b) ∧
    (∀ H ≤ G, ∀ V, Strict H F V ↔ Avoids H V ∧ Incidence (b.canonicalRate χ) (exactTable G b) V) ∧
    (∃ c : ℝ, 0 < c ∧ (∀ Q, Stable G Q → Q ≠ ⊥ → c ≤ b.canonicalRate χ Q) ∧
      ∀ H ≤ G, ∀ V, ∀ ε : ℝ, 0 < ε → ε ≤ c →
        ((∀ U ≤ V, U ≠ ⊥ → dim U + ε ≤ F (hull H U)) ↔
          Avoids H V ∧ ∀ Q ∈ exactTable G b, V ⊓ Q ≠ ⊥ → dim (V ⊓ Q) + ε ≤ b.canonicalRate χ Q)) := by
  exact bernoulli_criterion hg ho hχ (b.rates_of_finiteIndex hK ho hχ) p hb hc

end CompactOrbit
