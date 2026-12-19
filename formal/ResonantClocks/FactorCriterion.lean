import ResonantClocks.QuotientRank

/-! The open-set and every-regular-point versions of analytic
factorization. A quotient is represented in X with any complement. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module Filter Topology ResonantClocks.LabelPrice ResonantClocks.GenericRank
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {Ω : Set X}

open ResonantClocks.Factor

variable (e : Y ≃ₗ[ℝ] X) (G : X → Z) (F : X → T) (U : Submodule ℝ Y)
    (L : X →L[ℝ] X)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem pair_derivative {x : X} (hg : AnalyticAt ℝ G x) :
    fderiv ℝ (fun y => (G y,L y)) x = (fderiv ℝ G x).prod L :=
  (hg.differentiableAt.hasFDerivAt.prodMk L.hasFDerivAt).fderiv

theorem every_regular (ho : IsOpen Ω) (hg : AnalyticOnNhd ℝ G Ω) (hf : AnalyticOnNhd ℝ F Ω)
    (hl : L.ker = U.map e.toLinearMap)
    (hker : ∀ x ∈ Ω, finrank ℝ (U.map (differential e G x)) = peakRank Ω (differential e G) U →
      U ⊓ (differential e G x).ker ≤ (differential e F x).ker)
    (x : X) (hx : x ∈ Ω)
    (hr : finrank ℝ (U.map (differential e G x)) = peakRank Ω (differential e G) U) :
    Factors (fun y => (G y,L y)) F x := by
  have hreg := regular_near ho _ (differential_analytic e G hg) U hx hr
  apply of_kernel ((hg x hx).prod (L.analyticAt x)) (hf x hx)
  · filter_upwards [hreg] with y hy
    rw [pair_derivative G L (hg y hy.1),pair_derivative G L (hg x hx)]
    have h₁ := append_rank (fderiv ℝ G x) L e U hl
    have h₂ := append_rank (fderiv ℝ G y) L e U hl
    have he := hy.2.trans hr.symm
    unfold differential at he
    omega
  · filter_upwards [hreg] with y hy
    intro v hv
    rw [pair_derivative G L (hg y hy.1)] at hv
    have hp : v ∈ L.ker := congrArg Prod.snd hv
    rw [hl] at hp
    obtain ⟨w,hw,rfl⟩ := hp
    exact hker y hy.1 hy.2 ⟨hw,congrArg Prod.fst hv⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y] in
theorem patch_of_factor (ho : IsOpen Ω) (hg : AnalyticOnNhd ℝ G Ω)
    (hl : L.ker = U.map e.toLinearMap)
    (x : X) (hx : x ∈ Ω) (hb : Factors (fun y => (G y,L y)) F x) :
    ∃ S : Set X, S ⊆ Ω ∧ IsOpen S ∧ S.Nonempty ∧
      ∀ y ∈ S, U ⊓ (differential e G y).ker ≤ (differential e F y).ker := by
  have hd := hb.kernel ((ho.eventually_mem hx).mono fun y hy =>
    ((hg y hy).prod (L.analyticAt y)).differentiableAt)
  obtain ⟨S,hs,hS,hx'⟩ := mem_nhds_iff.mp ((ho.eventually_mem hx).and hd)
  refine ⟨S,fun _ h => (hs h).1,hS,⟨x,hx'⟩,?_⟩
  intro y hy v hv
  have hp : e v ∈ L.ker := by
    rw [hl]
    exact ⟨v,hv.1,rfl⟩
  apply (hs hy).2 (e v)
  rw [pair_derivative G L (hg y (hs hy).1)]
  exact Prod.ext hv.2 hp

end ResonantClocks.LabelTests
