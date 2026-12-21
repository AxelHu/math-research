import CompactOrbit.OrbitReach

/-!
# Finite component reduction for similarities

A nonzero scalar does not affect the readout row space. For an invariant
row space it suffices that the preserving subgroup have finite index in
the rotation group. We do not require normality in the coset argument.
-/

noncomputable section
namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {G K : Subgroup (E ≃ₗ[ℝ] E)}

theorem Stable.pullRow_eq {Q : Submodule ℝ E} (hQ : Stable G Q) (ho : OrthogonalAction G)
    {g : E ≃ₗ[ℝ] E} (hg : g ∈ G) : pullRow g Q = Q := by
  have h : (pullRow g Q)ᗮ = Qᗮ := by
    ext x
    rw [pullRow_orth]
    constructor
    · intro hx
      have hy : g.symm (g x) ∈ Qᗮ := hQ.orthogonal ho _ (G.inv_mem hg) _ hx
      simpa using hy
    · exact hQ.orthogonal ho g hg x
  simpa only [Submodule.orthogonal_orthogonal] using
    congrArg (fun P : Submodule ℝ E => Pᗮ) h

theorem pullRow_scalar {A B : E ≃ₗ[ℝ] E} {c : ℝ} (hc : c ≠ 0)
    (he : ∀ x, A x = c • B x) (Q : Submodule ℝ E) : pullRow A Q = pullRow B Q := by
  have h : (pullRow A Q)ᗮ = (pullRow B Q)ᗮ := by
    ext x
    rw [pullRow_orth, pullRow_orth, he]
    exact Submodule.smul_mem_iff _ hc
  simpa only [Submodule.orthogonal_orthogonal] using
    congrArg (fun P : Submodule ℝ E => Pᗮ) h

namespace Blocks
variable {I : Type*} [Fintype I] (b : Blocks I E)

/-- The scale and group element can be chosen separately for each letter. -/
def ScaledBy (K : Subgroup (E ≃ₗ[ℝ] E)) : Prop :=
  ∀ i, ∃ (g : K) (r : ℝ), r ≠ 0 ∧ ∀ x, b.linear i x = r • g.val x

omit [FiniteDimensional ℝ E] in
theorem word_scaled (h : b.ScaledBy K) (n : ℕ) (u : LetterWord I n) :
    ∃ (g : K) (r : ℝ), r ≠ 0 ∧ ∀ x, b.wordLinear n u x = r • g.val x := by
  induction n with
  | zero =>
    refine ⟨1, 1, one_ne_zero, ?_⟩
    intro x
    rw [one_smul]
    rfl
  | succ n ih =>
    obtain ⟨g, a, ha, hag⟩ := h (u 0)
    obtain ⟨k, r, hr, hkr⟩ := ih (Fin.tail u)
    refine ⟨g * k, a * r, mul_ne_zero ha hr, ?_⟩
    intro x
    change b.linear (u 0) (b.wordLinear n (Fin.tail u) x) = (a*r) • (g.val (k.val x))
    rw [hag, hkr, map_smul, smul_smul]

theorem finite_orbit_of_finiteIndex [(G.subgroupOf K).FiniteIndex]
    (hb : b.ScaledBy K) (ho : OrthogonalAction G)
    {Q : Submodule ℝ E} (hQ : Stable G Q) : (b.rowOrbit Q).Finite := by
  let N := G.subgroupOf K
  let rep : K ⧸ N → K := Quotient.out
  have hrep (z : K ⧸ N) : ((rep z : K) : K ⧸ N) = z := Quotient.out_eq z
  haveI : Finite (K ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range (fun z : K ⧸ N => pullRow ((rep z).val)⁻¹ Q)).subset ?_
  rintro _ ⟨n, u, rfl⟩
  obtain ⟨g, r, hr, he⟩ := b.word_scaled hb n u
  let z : K ⧸ N := (g⁻¹ : K)
  refine ⟨z, ?_⟩
  have hrp : ((g⁻¹ : K) : K ⧸ N) = ((rep z : K) : K ⧸ N) := (hrep z).symm
  have hin : (g⁻¹)⁻¹ * rep z ∈ N := QuotientGroup.eq.mp hrp
  rw [inv_inv] at hin
  have hst := hQ.pullRow_eq ho (g := g.val * (rep z).val) hin
  rw [pullRow_mul] at hst
  rw [pullRow_scalar hr he]
  apply pullRow_injective (rep z).val
  rw [← pullRow_mul, inv_mul_cancel, pullRow_one, hst]

end Blocks
end CompactOrbit
