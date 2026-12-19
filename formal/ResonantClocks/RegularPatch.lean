import ResonantClocks.TypicalKernel

/-! Maximal restricted rank is an open dense condition in a connected
analytic family. The proof uses one nonzero minor, also at rank zero.
No reference measure is needed. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module Filter Topology ResonantClocks.LabelPrice ResonantClocks.GenericRank

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {Ω : Set X}

def peakRank (Ω : Set X) (P : X → Y →ₗ[ℝ] Z) (U : Submodule ℝ Y) : ℕ :=
  maximumRank (fun a : Ω => P a.val) U

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ Z] in
theorem rank_le_peak (P : X → Y →ₗ[ℝ] Z) (U : Submodule ℝ Y) {x : X} (hx : x ∈ Ω) :
    finrank ℝ (U.map (P x)) ≤ peakRank Ω P U :=
  le_ciSup (rankFamily_bounded (fun a : Ω => P a.val) U) (⟨x,hx⟩ : Ω)

theorem regular_patch (hΩ : IsPreconnected Ω)
    (P : X → Y →ₗ[ℝ] Z) (hp : ∀ y, AnalyticOnNhd ℝ (fun x => P x y) Ω)
    (U : Submodule ℝ Y) {S : Set X}
    (hs : S ⊆ Ω) (ho : IsOpen S) (hn : S.Nonempty) :
    ∃ R : Set X, R ⊆ S ∧ IsOpen R ∧ R.Nonempty ∧
      ∀ x ∈ R, finrank ℝ (U.map (P x)) = peakRank Ω P U := by
  letI : Nonempty Ω := (hn.mono hs).to_subtype
  let F := fun a : Ω => P a.val
  obtain ⟨a,ha⟩ := Nat.sSup_mem (Set.range_nonempty _) (rankFamily_bounded F U)
  change finrank ℝ (U.map (P a.val)) = peakRank Ω P U at ha
  obtain ⟨g,hg,hga,hr⟩ := analytic_minor (fun x => (P x).domRestrict U)
    (fun y => hp y.val) a.val
  have hne : ∃ x ∈ S, g x ≠ 0 := by
    by_contra! he
    obtain ⟨x,hx⟩ := hn
    have hz : g =ᶠ[𝓝 x] fun _ => 0 := (ho.eventually_mem hx).mono he
    have hzero := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΩ (hs hx) hz
    exact one_ne_zero (hga.symm.trans (hzero a.property))
  obtain ⟨x,hx,hgx⟩ := hne
  obtain ⟨R,hR,hopen,hx'⟩ := mem_nhds_iff.mp ((ho.eventually_mem hx).and
    ((hg x (hs hx)).continuousAt.eventually_ne hgx))
  refine ⟨R,fun _ hz => (hR hz).1,hopen,⟨x,hx'⟩,?_⟩
  intro z hz
  have hle := hr z (hR hz).2
  rw [LinearMap.range_domRestrict,LinearMap.range_domRestrict,ha] at hle
  exact le_antisymm (rank_le_peak P U (hs (hR hz).1)) hle

end ResonantClocks.LabelTests
