import CutOverlaps.ConformalDimensionFormula
import CutOverlaps.ConformalPrefixFormula
import CutOverlaps.ConformalScoring

/-! The common fixed point branch of §1.4.4, with no external formula or spectral assumptions beyond the original source conditions. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Ω : Set E} {o : E} {ζ : Option E} {f : A → Lift E} {g : A → Option E → Option E}

open Spectrum
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

variable [Nontrivial E]
variable (family : OpenFamily Ω g) (ho : o ∈ Ω)

include family ho in
theorem Relocation.report (c : Relocation Ω g ζ) :
    ∃ (z : Exterior.Stage c.F c.r (c.moved o)) (D : Prefix.Trial A → ℝ), Report c o z D := by
  let S := c.system family ho
  let z := (c.stable family ho).stage (c.coded family ho) (Classical.arbitrary _)
  obtain ⟨D,score,valid⟩ := c.ratios.all_scores S
  refine ⟨z,D,(family.solution ho).2.1,c.coded family ho,S,
    c.stationary family ho z,score,valid,?_,?_,?_⟩
  · intro ρ _ h Q
    exact ⟨S.chi_positive Q,Q.information_nn ρ h,Q.rate ρ h⟩
  · obtain ⟨b,lub,dims⟩ := S.dimensions valid
    obtain ⟨_,Q,rfl⟩ := lub.nonempty
    have nn := (score Q).nonneg.trans (lub.1 (mem_range_self Q))
    exact ⟨b,lub,c.pull_dimensions family ho nn dims⟩
  intro ρ _ h q hq sq
  obtain ⟨b,lub,lim⟩ := S.variational valid ρ h hq sq
  exact ⟨b,lub,fun e => c.pull_grid family ho ρ e hq sq (lim e)⟩

end Exterior

open Exterior
namespace OpenFamily
variable {Ω : Set E} {o : E} {ζ : Option E} {g : A → Option E → Option E}
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (family : OpenFamily Ω g) (ho : o ∈ Ω)
include family ho

theorem exterior (outside : ζ ∉ some '' Ω) (fix : ∀ i, g i ζ = ζ) :
    ∃ (c : Relocation Ω g ζ) (z : Exterior.Stage c.F c.r (c.moved o)) (D : Spectrum.Prefix.Trial A → ℝ),
      Exterior.Report c o z D := by
  obtain ⟨c⟩ := family.relocate ho outside fix
  exact ⟨c,c.report family ho⟩

theorem common_fixed (fix : ∀ i, g i ζ = ζ) :
    (∃ x ∈ Ω, ζ = some x ∧ attractor g o = {x}) ∨
    (∃ (c : Relocation Ω g ζ) (z : Exterior.Stage c.F c.r (c.moved o)) (D : Spectrum.Prefix.Trial A → ℝ),
      Exterior.Report c o z D) := by
  by_cases hi : ζ ∈ some '' Ω
  · obtain ⟨x,hx,rfl⟩ := hi
    exact Or.inl ⟨x,hx,rfl,family.common_inside ho hx fix⟩
  exact Or.inr (family.exterior ho hi fix)

end OpenFamily

end CutOverlaps.Lorentz
end

/-! A restriction of the variational principles at a common exterior fixed point.
One may prescribe an arbitrary minimum length and insist that all
the words within each trial are permutations of each other. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace CutOverlaps.Lorentz
open Spectrum Prefix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Ω : Set E} {o : E} {ζ : Option E} {g : A → Option E → Option E}
    {c : Exterior.Relocation Ω g ζ} {z : Exterior.Stage c.F c.r (c.moved o)}
    {D : Trial A → ℝ} {ρ : Measure (ℕ → A)} [IsProbabilityMeasure ρ]

theorem Exterior.Report.balanced (report : Exterior.Report c o z D)
    (h : LS ρ) {t b : ℝ} (ht : 0 ≤ t) (N : ℕ)
    (lub : IsLUB (range (objective ρ c.r D t)) b) :
    IsLUB (objective ρ c.r D t '' {Q : Trial A | Q.Balanced N}) b :=
  report.system.balanced_lub report.projected ρ h N ht lub

theorem Exterior.Report.balanced_sets (report : Exterior.Report c o z D)
    (N : ℕ) :
    ∃ b : ℝ, IsLUB (D '' {Q : Trial A | Q.Balanced N}) b ∧
      Distinct.Dimensions (attractor g o) b := by
  obtain ⟨b,lub,sets⟩ := report.sets
  obtain ⟨a,all,restricted,_⟩ := report.system.balanced_dimensions report.projected
  have eq := all.unique lub
  subst a
  exact ⟨b,restricted N,sets⟩

theorem Exterior.Report.balanced_orders (report : Exterior.Report c o z D)
    (h : LS ρ) {q : ℝ} (hq : 0 < q) (sq : q < 1) :
    ∃ b : ℝ, (∀ N, IsLUB (objective ρ c.r D (q/(1-q)) ''
      {Q : Trial A | Q.Balanced N}) b) ∧
      ∀ {d : ℕ} (e : Spectrum.Axes E d),
        Tendsto (fun t : ℝ =>
          (1-q)⁻¹ * (Real.log (∑ k ∈ labels e report.compact t,
            (ρ.real {x | tag e t (oneCode g o x) = k})^q) / Real.log 2) / t)
          atTop (𝓝 b) := by
  obtain ⟨b,lub,lim⟩ := report.orders ρ h q hq sq
  exact ⟨b,fun N => report.balanced h (div_pos hq (sub_pos.mpr sq)).le N lub,lim⟩

end CutOverlaps.Lorentz
end
