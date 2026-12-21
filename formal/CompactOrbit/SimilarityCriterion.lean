import CompactOrbit.Similarities

/-!
# Exact-map entropy and the common incidence test for similarities

G represents the identity component, K the whole rotation group. The
first theorem in this file needs no projection dimension estimates.
-/

noncomputable section
open Filter Topology
namespace CompactOrbit

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {G K : Subgroup (E ≃ₗ[ℝ] E)} [(G.subgroupOf K).FiniteIndex]
  {O : I → E ≃ₗ[ℝ] E} {r : I → ℝ} {b : Blocks I E}

namespace Blocks

/-- The unnormalized R in the paper, in nats per original letter. -/
def rawRate (b : Blocks I E) : Submodule ℝ E → ℝ := b.canonicalRate 1

/-- The exact reading entropy has a common rate on the full rotation
orbit, including the case of a periodic walk on the components. -/
theorem Similarities.raw_rates (h : b.Similarities K O r) (hle : G ≤ K)
    (hgen : ∀ g ∈ K, (g : E → E) ∈ rotationClosure O) :
    b.rawRate ⊥ = 0 ∧ ∀ Q, Stable G Q →
      (Tendsto (fun n => b.readEntropy Q n / n) atTop (𝓝 (b.rawRate Q))) ∧
      (b.canonicalRate (b.meanLoss r) Q = b.rawRate Q / b.meanLoss r) ∧
      ∀ g ∈ K, Tendsto (fun n => b.readEntropy (Q.comap g.toLinearMap) n / n)
        atTop (𝓝 (b.rawRate Q)) := by
  refine ⟨b.canonicalRate_bot 1, ?_⟩
  intro Q hQ
  have hf := b.finite_orbit_of_finiteIndex h.scaledBy (h.component hle) hQ
  obtain ⟨d, hd⟩ := b.orbit_rate hf 1 one_pos
  have hm : b.rawRate Q = d := (hd Q (b.rowOrbit_self Q)).limUnder_eq
  rw [hm]
  simp only [mul_one] at hd
  have hq := hd Q (b.rowOrbit_self Q)
  refine ⟨hq, ?_, ?_⟩
  · have ht := hq.div (tendsto_const_nhds (x := b.meanLoss r)) h.meanLoss_pos.ne'
    unfold canonicalRate
    simp only [div_mul_eq_div_div]
    exact ht.limUnder_eq
  · intro g hg
    have hn := b.orbit_of_closure hf h.hasRotations (hgen g hg)
    rw [h.orthogonal.pullRow_comap hg] at hn
    exact hd _ hn

end Blocks

/-- The entropy inputs come from the word maps and the contraction ratios.
The three remaining profile estimates concern projection dimensions. -/
theorem similarity_criterion {F : Submodule ℝ E → ℝ}
    (h : b.Similarities K O r) (hle : G ≤ K)
    (hk : IsCompact b.carrier) (hs : vectorSpan ℝ b.carrier = ⊤)
    (p : Profile F) (hb : OrbitBound G F)
    (hc : ComponentInf G F (b.canonicalRate (b.meanLoss r))) :
    let R := b.canonicalRate (b.meanLoss r)
    (exactTable G b).Countable ∧
    (∀ Q ∈ exactTable G b, Stable G Q) ∧
    Formula F R (exactTable G b) ∧
    (∀ H ≤ G, ∀ V, Strict H F V ↔ Avoids H V ∧ Incidence R (exactTable G b) V) ∧
    (∃ c : ℝ, 0 < c ∧ (∀ Q, Stable G Q → Q ≠ ⊥ → c ≤ R Q) ∧
      ∀ H ≤ G, ∀ V, ∀ ε : ℝ, 0 < ε → ε ≤ c →
        ((∀ U ≤ V, U ≠ ⊥ → dim U + ε ≤ F (hull H U)) ↔
          Avoids H V ∧ ∀ Q ∈ exactTable G b, V ⊓ Q ≠ ⊥ → dim (V ⊓ Q) + ε ≤ R Q)) :=
  bernoulli_criterion_of_finiteIndex h.scaledBy (h.geometry hk hs) (h.component hle)
    h.meanLoss_pos p hb hc

end CompactOrbit
