import ResonantClocks.ProductTestMinimum
import ResonantClocks.FreeObservations

/-! The closure criterion in terms of the original quotient formula
on products of invariant class subspaces. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module PadicOverlap Filter Topology
variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j)) {W A : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → A j n → Y j)
    (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    {q h : ∀ j, Submodule ℝ (Y j) → ℝ}
    {Ω : Set X} (e : (∀ j, Y j) ≃ₗ[ℝ] X) (G : X → Z)

theorem class_closure (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (hg : AnalyticOnNhd ℝ G Ω)
    (hl : ClassRates H B μ time h)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n) (hq : Nested H q h)
    {d : ℝ} (ha : classMinimum H q (peakRank Ω (differential e G)) d) :
    ∃ U, invariant H U ∧
      (peakRank Ω (differential e G) (Submodule.pi Set.univ U) : ℝ) +
        (∑ j, q j (U j)) = d ∧
      (∀ V, invariant H V →
        (peakRank Ω (differential e G) (Submodule.pi Set.univ V) : ℝ) +
          (∑ j, q j (V j)) = d → Submodule.pi Set.univ U ≤ Submodule.pi Set.univ V) ∧
      ∀ F : X → T, AnalyticOnNhd ℝ F Ω → ∀ b : ℝ,
        classMinimum H q (peakRank Ω (differential e fun x => (G x,F x))) b →
        (b = d ↔ ∃ S : Set X, S ⊆ Ω ∧ IsOpen S ∧ S.Nonempty ∧
          ∀ x ∈ S, ∀ v : ∀ j, Y j, (∀ j, v j ∈ U j) →
            fderiv ℝ G x (e v) = 0 → fderiv ℝ F x (e v) = 0) := by
  have hs := submodular_class_quotient H B μ time hl ht hq
  have hmin := (product_minimum H _ _ _).mpr ha
  obtain ⟨W,hw,hfree⟩ := free_observations (T := T) e G ho hΩ hg hs hmin
  obtain ⟨U,hu,rfl⟩ := (stable_iff H _).mp hw.1
  refine ⟨U,hu,?_,?_,?_⟩
  · simpa only [genericValue,peakRank,sumPrice,factor_pi] using hw.2.1
  · intro V hv he
    apply hw.2.2 _ (pi_stable H hv)
    simpa only [genericValue,peakRank,sumPrice,factor_pi] using he
  intro F hf b hb
  rw [(hfree F hf b ((product_minimum H _ _ _).mpr hb)).2]
  constructor
  · rintro ⟨S,hs',hS,hn,hr⟩
    exact ⟨S,hs',hS,hn,fun x hx v hv hzero =>
      hr x hx ⟨Submodule.mem_pi.mpr fun j _ => hv j,hzero⟩⟩
  · rintro ⟨S,hs',hS,hn,hr⟩
    refine ⟨S,hs',hS,hn,?_⟩
    intro x hx v hv
    exact hr x hx v (fun j => Submodule.mem_pi.mp hv.1 j (Set.mem_univ _)) hv.2

end ResonantClocks.LabelTests
