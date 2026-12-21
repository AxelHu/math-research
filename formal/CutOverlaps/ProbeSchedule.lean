import CutOverlaps.ProbeLaw

/-! A concrete sequence of sufficient lengths and report parameters
is obtained before selecting probes. We never require a probe
construction for every possible combination of constants. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase

variable {A 𝕜 K : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {p : Process A}

theorem probe_schedule (ι : Type*) (s : Presentation r.inner K)
    (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (sub : Z ⊆ I)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (zero : ∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r (a+3) q) :
    ∃ R D₀ : ℕ → ℕ, ∃ L : ℕ → ℝ, (∀ a, 0 < R a ∧ 0 ≤ L a) ∧
      ∀ θ : ℝ, (∀ a : ℕ, 0 < a → Nonempty (ProbeLaw ι p r s θ a (R a) (D₀ a) (L a))) →
        Families ι p s θ := by
  obtain ⟨B,base,bounded⟩ := outer_bound r.extension
  have step (a : ℕ) : ∃ R D₀ : ℕ, ∃ L : ℝ, (0 < R ∧ 0 ≤ L) ∧
      (0 < a → ∀ θ : ℝ, Nonempty (ProbeLaw ι p r s θ a R D₀ L) →
        Nonempty (Law ι p s θ a)) := by
    by_cases ha : 0 < a
    · obtain ⟨q,hq,off⟩ := zero a ha
      obtain ⟨R,hR,L,hL,loc⟩ := off.uniform hq p hp compact live sub forward small moves
        (by norm_num : (0:ℝ) < 1/4) (by norm_num)
      obtain ⟨D₀,high⟩ := exists_nat_gt (max (width A) (1+L*(1+B)))
      have enough := max_le_iff.mp high.le
      refine ⟨R,D₀,L,⟨hR,hL⟩,?_⟩
      rintro _ θ ⟨probes⟩
      exact ⟨probes.law ha loc base hL enough.1 enough.2 bounded⟩
    exact ⟨1,0,0,⟨by decide,le_rfl⟩,fun h => False.elim (ha h)⟩
  choose R D₀ L plan using step
  exact ⟨R,D₀,L,fun a => (plan a).1,fun θ probes a ha => (plan a).2 ha θ (probes a ha)⟩

end CutOverlaps.Geometric
