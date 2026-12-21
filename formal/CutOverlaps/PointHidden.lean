import CutOverlaps.ReadableGrid

/-! Conditional pointwise spelling information. The lower
bound works for arbitrary precision schedules. The upper bound
uses the grid slope strictly above the Lyapunov exponent. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Information

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

theorem hidden_lower (L : ℕ → ℕ) {t : ℝ}
    (lt : t < hiddenRate p (s.observed s.on_core)) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, n*t ≤ bill p (s.coding.cell 0 (L n)) n x := by
  choose R eq using fun n => s.grid_reading s.on_core 0 (L n)
  have low := observed_lower s s.on_core R p lt
  simp only [eq] at low
  exact low

include d live sub in
theorem hidden_upper {L : ℕ → ℕ} {a t : ℝ} (above : s.lyapunov p < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n)
    (gt : hiddenRate p (s.observed s.on_core) < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, bill p (s.coding.cell 0 (L n)) n x ≤ n*t := by
  obtain ⟨m,near⟩ := exists_lt_of_ciInf_lt gt
  obtain ⟨R,h⟩ := (s.observed s.on_core).near_cost p.law (words A 1) (Grid.past A m)
    (sub_pos.mpr near)
  exact (s.grid_history d live sub p above fine m R).upper
    (h.trans_eq (add_sub_cancel _ _))

include d live sub in
theorem hidden_information {L : ℕ → ℕ} {a : ℝ} (above : s.lyapunov p < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n) :
    ∀ᵐ x ∂p.law, Tendsto (fun n : ℕ => bill p (s.coding.cell 0 (L n)) n x / n) atTop
      (𝓝 (hiddenRate p (s.observed s.on_core))) :=
  almost_limit (fun _ => s.hidden_lower p L)
    (fun _ => s.hidden_upper d live sub p above fine)

end CutOverlaps.Phase.Presentation
