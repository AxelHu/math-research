import ResonantClocks.AnalyticZeroSet
import ResonantClocks.RankMinor
import ResonantClocks.LabelPrice

/-! Almost sure maximality of all restricted ranks in a fixed countable
family. Typicality refers to the original product law on the parameter
space. The space being observed can be completely different. -/
noncomputable section
namespace ResonantClocks.GenericRank
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open Module ResonantClocks.Sublevel ResonantClocks.LabelPrice

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))

variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem ae_maximum (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω)
    (L : (∀ i, E i) → Y →ₗ[ℝ] Z)
    (hL : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω) (V : Submodule ℝ Y) :
    ∀ᵐ x ∂law D, x ∈ Ω →
      finrank ℝ (V.map (L x)) = maximumRank (fun a : Ω => L a.val) V := by
  by_cases hn : Ω.Nonempty
  · letI : Nonempty Ω := hn.to_subtype
    let F := fun a : Ω => L a.val
    have hB := rankFamily_bounded F V
    obtain ⟨a,ha⟩ := Nat.sSup_mem (Set.range_nonempty _) hB
    change finrank ℝ (V.map (L a.val)) = maximumRank F V at ha
    obtain ⟨g,hg,hga,hr⟩ := analytic_minor (fun x => (L x).domRestrict V)
      (fun y => hL y.val) a.val
    have he := ae_nonzero D hf ho hΩ hg ⟨a.val,a.property,hga.symm ▸ one_ne_zero⟩
    filter_upwards [he] with x hx
    intro h
    apply le_antisymm (le_ciSup hB (⟨x,h⟩ : Ω))
    have hu := hr x (hx h)
    rw [LinearMap.range_domRestrict,LinearMap.range_domRestrict] at hu
    exact ha.ge.trans hu
  · exact ae_of_all _ fun x hx => (hn ⟨x,hx⟩).elim

theorem simultaneous (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω)
    (L : (∀ i, E i) → Y →ₗ[ℝ] Z)
    (hL : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    {S : Set (Submodule ℝ Y)} (hS : S.Countable) :
    ∀ᵐ x ∂law D, x ∈ Ω → ∀ V ∈ S,
      finrank ℝ (V.map (L x)) = maximumRank (fun a : Ω => L a.val) V := by
  letI : Countable S := hS.to_subtype
  have he := ae_all_iff.mpr fun V : S => ae_maximum D hf ho hΩ L hL V.val
  filter_upwards [he] with x hx
  exact fun h V hV => hx ⟨V,hV⟩ h

end ResonantClocks.GenericRank
