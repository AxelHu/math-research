import CompactOrbit.OrbitClosure
import CompactOrbit.CanonicalRate

/-!
# From actual similarities to the normalized entropy law
-/

noncomputable section
open Filter Topology
namespace CompactOrbit

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G K : Subgroup (E ≃ₗ[ℝ] E)} {O : I → E ≃ₗ[ℝ] E} {r : I → ℝ}

theorem OrthogonalAction.pullRow_comap [FiniteDimensional ℝ E]
    (ho : OrthogonalAction K) {g : E ≃ₗ[ℝ] E} (hg : g ∈ K) (Q : Submodule ℝ E) :
    pullRow g Q = Q.comap g.toLinearMap := by
  have he : (pullRow g Q)ᗮ = (Q.comap g.toLinearMap)ᗮ := by
    ext x
    rw [pullRow_orth, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    constructor
    · intro h y hy
      rw [← ho g hg y x]
      exact h _ hy
    · intro h z hz
      obtain ⟨y, rfl⟩ := g.surjective z
      rw [ho g hg]
      exact h y hz
  simpa only [Submodule.orthogonal_orthogonal] using
    congrArg (fun P : Submodule ℝ E => Pᗮ) he

namespace Blocks

/-- Required data of the linear parts. The translations, probabilities
and attractor equations are those in Blocks. -/
structure Similarities (b : Blocks I E) (K : Subgroup (E ≃ₗ[ℝ] E))
    (O : I → E ≃ₗ[ℝ] E) (r : I → ℝ) : Prop where
  orthogonal : OrthogonalAction K
  mem : ∀ i, O i ∈ K
  positive : ∀ i, 0 < r i
  shrink : ∀ i, r i < 1
  factor : ∀ i x, b.linear i x = r i • O i x

def meanLoss (b : Blocks I E) (r : I → ℝ) : ℝ :=
  ∑ i, b.weight i * -Real.log (r i)

variable {b : Blocks I E}

namespace Similarities

theorem hasRotations (h : b.Similarities K O r) : b.HasRotations O :=
  fun i => ⟨r i, (h.positive i).ne', h.factor i⟩

theorem scaledBy (h : b.Similarities K O r) : b.ScaledBy K :=
  fun i => ⟨⟨O i, h.mem i⟩, r i, (h.positive i).ne', h.factor i⟩

theorem meanLoss_pos (h : b.Similarities K O r) : 0 < b.meanLoss r := by
  obtain ⟨i, _⟩ := b.covers b.point b.mem
  exact Finset.sum_pos
    (fun j _ => mul_pos (b.pos j) (neg_pos.mpr (Real.log_neg (h.positive j) (h.shrink j))))
    ⟨i, Finset.mem_univ i⟩

theorem distance (h : b.Similarities K O r) (i : I) (x y : E) :
    dist (b.step i x) (b.step i y) = r i * dist x y := by
  rw [step, step, dist_add_right, dist_eq_norm, ← map_sub, h.factor, norm_smul,
    Real.norm_of_nonneg (h.positive i).le, norm_eq_sqrt_real_inner,
    h.orthogonal _ (h.mem i), ← norm_eq_sqrt_real_inner, dist_eq_norm]

theorem geometry (h : b.Similarities K O r) (hc : IsCompact b.carrier)
    (hs : vectorSpan ℝ b.carrier = ⊤) : b.Geometry := by
  obtain ⟨i, _⟩ := b.covers b.point b.mem
  have hn : (Finset.univ : Finset I).Nonempty := ⟨i, Finset.mem_univ i⟩
  let ρ := Finset.univ.sup' hn r
  have hle (j : I) : r j ≤ ρ := Finset.le_sup' r (Finset.mem_univ j)
  refine ⟨hc, hs, ρ, (h.positive i).le.trans (hle i), ?_, ?_⟩
  · exact (Finset.sup'_lt_iff hn).mpr fun j _ => h.shrink j
  · intro j x y
    rw [h.distance]
    exact mul_le_mul_of_nonneg_right (hle j) dist_nonneg

theorem component (h : b.Similarities K O r) (hle : G ≤ K) :
    OrthogonalAction G := fun g hg => h.orthogonal g (hle hg)

variable [FiniteDimensional ℝ E] [(G.subgroupOf K).FiniteIndex]

/-- The same limit holds on every rotated plane. Membership of g in the
pointwise closure of the generated group suffices. -/
theorem rotated_limit (h : b.Similarities K O r) (hle : G ≤ K)
    {Q : Submodule ℝ E} (hQ : Stable G Q) {g : E ≃ₗ[ℝ] E}
    (hg : g ∈ K) (hlim : (g : E → E) ∈ rotationClosure O) :
    Tendsto (fun n => b.readEntropy (Q.comap g.toLinearMap) n / (n * b.meanLoss r))
      atTop (𝓝 (b.canonicalRate (b.meanLoss r) Q)) := by
  have hf := b.finite_orbit_of_finiteIndex h.scaledBy (h.component hle) hQ
  obtain ⟨d, hd⟩ := b.orbit_rate hf _ h.meanLoss_pos
  have hm := b.orbit_of_closure hf h.hasRotations hlim
  rw [h.orthogonal.pullRow_comap hg] at hm
  have hrate : b.canonicalRate (b.meanLoss r) Q = d := (hd Q (b.rowOrbit_self Q)).limUnder_eq
  rw [hrate]
  exact hd _ hm

end Similarities
end Blocks
end CompactOrbit
