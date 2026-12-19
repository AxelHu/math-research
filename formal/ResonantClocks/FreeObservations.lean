import ResonantClocks.QuotientSubmodular

/-! A single invariant kernel describes all dimension-preserving
analytic augmentations. The hypotheses are the two attained formulas
for the actual derivatives, with no choice of maximizing point. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module Filter Topology ResonantClocks.LabelPrice ResonantClocks.GenericRank

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {Ω : Set X}

open ResonantClocks.Sublevel

variable {H : Set (Y →ₗ[ℝ] Y)} {q : Submodule ℝ Y → ℝ}
    (e : Y ≃ₗ[ℝ] X) (G : X → Z) (F : X → T)

def differential (x : X) : Y →ₗ[ℝ] Z := (fderiv ℝ G x).toLinearMap.comp e.toLinearMap

omit [FiniteDimensional ℝ Y] in
theorem differential_analytic (hg : AnalyticOnNhd ℝ G Ω) (y : Y) :
    AnalyticOnNhd ℝ (fun x => differential e G x y) Ω :=
  fun x hx => dir_analytic (hg x hx) (e y)

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ T] in
theorem differential_pair (hg : AnalyticOnNhd ℝ G Ω) (hf : AnalyticOnNhd ℝ F Ω) :
    Set.EqOn (differential e fun x => (G x,F x))
      (fun x => (differential e G x).prod (differential e F x)) Ω := by
  intro x hx
  have hp := ((hg x hx).differentiableAt.hasFDerivAt.prodMk
    (hf x hx).differentiableAt.hasFDerivAt).fderiv
  ext y <;> simp only [differential,hp] <;> rfl

theorem free_observations (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (hg : AnalyticOnNhd ℝ G Ω) (hs : submodular H q) {d : ℝ}
    (ha : attains H (genericValue Ω (differential e G) q) d) :
    ∃ U, leastKernel H (genericValue Ω (differential e G) q) d U ∧
      ∀ F : X → T, AnalyticOnNhd ℝ F Ω → ∀ b : ℝ,
        attains H (genericValue Ω (differential e fun x => (G x,F x)) q) b →
        (b = d ↔ ∀ x ∈ Ω,
          finrank ℝ (U.map (differential e G x)) = peakRank Ω (differential e G) U →
            U ⊓ (differential e G x).ker ≤ (differential e F x).ker) ∧
        (b = d ↔ ∃ S : Set X, S ⊆ Ω ∧ IsOpen S ∧ S.Nonempty ∧
          ∀ x ∈ S, U ⊓ (differential e G x).ker ≤ (differential e F x).ker) := by
  have hp := differential_analytic e G hg
  obtain ⟨U,hc,_⟩ := analytic_least ho hΩ _ hp hs ha
  refine ⟨U,hc,?_⟩
  intro F hf b hb
  have eq : (fun x : Ω => differential e (fun z => (G z,F z)) x.val) =
      fun x : Ω => (differential e G x.val).prod (differential e F x.val) :=
    funext fun x => differential_pair e G F hg hf x.property
  unfold genericValue at hb
  rw [eq] at hb
  exact analytic_closure ho hΩ _ hp _ (differential_analytic e F hf) ha hb hc

end ResonantClocks.LabelTests
