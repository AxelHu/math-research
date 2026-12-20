import DistinctPressure.DirectBranch
import DistinctPressure.DirectMonomials
import DistinctPressure.StationaryInvariant

/-!
Analytic pullback rigidity in a coordinate in which one generator is a
strict dilation. The common finite-dimensional subspace is arbitrary.
-/

noncomputable section

open Set Module Polynomial

namespace DistinctPressure

variable {K : Set ℝ} {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- The linearizing coordinate is already chosen. The other generators
are recorded as real functions, but only their germs along K are used. -/
structure DilationModel (K : Set ℝ) (g : ι → ℝ → ℝ) : Prop where
  infinite : K.Infinite
  convex : Convex ℝ K
  uniqueDiff : UniqueDiffOn ℝ K
  zero : (0 : ℝ) ∈ K
  maps : ∀ i, MapsTo (g i) K K
  regular : ∀ i x, x ∈ K → deriv (g i) x ≠ 0
  dilation : ∃ i a, a ≠ 0 ∧ |a| < 1 ∧ ∀ x ∈ K, g i x = a*x
  moving : ∃ i, g i 0 ≠ 0

def PullsBack (G : GermFields K V) (T : ι → V →ₗ[ℝ] V) (g : ι → ℝ → ℝ) : Prop :=
  ∀ i v x, x ∈ K → G.f (T i v) x = G.f v (g i x) / deriv (g i) x

variable {g : ι → ℝ → ℝ} {T : ι → V →ₗ[ℝ] V} {G : GermFields K V}

theorem DilationModel.projective_of_finite [Nontrivial V] [FiniteDimensional ℝ V]
    (h : DilationModel K g) (hT : PullsBack G T g) :
    ∀ i, ProjectiveOn K (g i) := by
  obtain ⟨i, a, ha, ha', he⟩ := h.dilation
  have hd (x : ℝ) (hx : x ∈ K) : deriv (g i) x = a := by
    have hf : HasDerivAt (fun t => a*t) a x := by
      simpa using (hasDerivAt_id' x).const_mul a
    have hg := (differentiableAt_of_deriv_ne_zero (h.regular i x hx)).hasDerivAt
    exact (hg.hasDerivWithinAt.derivWithin (h.uniqueDiff x hx)).symm.trans
      ((hf.hasDerivWithinAt.congr_of_mem he hx).derivWithin (h.uniqueDiff x hx))
  have hs (v : V) (x : ℝ) (hx : x ∈ K) : G.f (T i v) x = G.f v (a*x) / a := by
    rw [hT i v x hx, he x hx, hd x hx]
  obtain ⟨n, hpoly, ⟨vn, hn⟩, hconst⟩ := G.dilation_monomials h.convex.isPreconnected
    h.uniqueDiff h.zero (T i) a ha ha' hs
  obtain ⟨k, hk⟩ := h.moving
  have hm : G.f (T k vn) 0 ≠ 0 := by
    rw [hT k vn 0 h.zero, hn _ (h.maps k h.zero)]
    exact div_ne_zero (pow_ne_zero _ hk) (h.regular k 0 h.zero)
  obtain ⟨v₀, h₀⟩ := hconst ⟨T k vn, hm⟩
  intro j
  obtain ⟨P, dp, hp⟩ := hpoly (T j v₀)
  obtain ⟨Q, dq, hq⟩ := hpoly (T j vn)
  apply projective_of_two_monomials h.infinite h.convex h.uniqueDiff dp dq
  · intro x hx
    rw [hp x hx, hT j v₀ x hx, h₀ _ (h.maps j hx), div_mul_cancel₀ _ (h.regular j x hx)]
  · intro x hx
    rw [hq x hx, hp x hx, hT j v₀ x hx, hT j vn x hx, h₀ _ (h.maps j hx), hn _ (h.maps j hx)]
    simp only [div_eq_mul_inv]
    ring

/-- Forward invariance already forces joint projectivity. -/
theorem DilationModel.projective_of_invariant (h : DilationModel K g)
    (hT : PullsBack G T g) (E : Submodule ℝ V) (hne : E ≠ ⊥)
    (hfin : FiniteDimensional ℝ E) (he : ∀ i, E.map (T i) ≤ E) :
    ∀ i, ProjectiveOn K (g i) := by
  letI := Submodule.nontrivial_iff_ne_bot.mpr hne
  let A := fun i => (T i).restrict (p := E) (q := E)
    (fun x hx => he i (Submodule.mem_map_of_mem hx))
  have ht : PullsBack (G.restrict E) A g := fun i v x hx => hT i v x hx
  exact h.projective_of_finite ht

theorem DilationModel.noFiniteInvariant (h : DilationModel K g)
    (hT : PullsBack G T g) (hn : ¬ ∀ i, ProjectiveOn K (g i)) : NoFiniteInvariant T := by
  intro E hfin he
  by_contra hne
  exact hn (h.projective_of_invariant hT E hne hfin (fun i => (he i).le))

end DistinctPressure
