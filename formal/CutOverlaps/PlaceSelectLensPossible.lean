import CutOverlaps.PlaceSelectLensPolar

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Ω₀ Γ Y X : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [MeasurableSpace Y]
    {μ : Measure Ω₀} {γ : Measure Γ} {ν : Measure Y} {β δ ρ ε : ℝ}
    {P V₀ O H₀ F₀ : Cells Ω₀} {R : Set Ω₀} {code : Ω₀ → X} {x : X → ℂ}

/-- A true outcome under f can also be explained by a witness under h.
Only the true outcome requires measurability. -/
def fits (f h : Γ → Y → ℂ) (ρ : ℝ) (T : Set (Γ × Y)) : Set (Γ × Y) :=
  {p | ∃ y ∈ rows T p.1, dist (f p.1 p.2) (h p.1 y) < ρ}

theorem fits_meas [Fintype Γ] [MeasurableSingletonClass Γ]
    {f : Γ → Y → ℂ} (mf : ∀ g, Measurable (f g)) (h : Γ → Y → ℂ) (T : Set (Γ × Y)) :
    MeasurableSet (fits f h ρ T) := by
  let D := fun g => ⋃ y ∈ rows T g, ball (h g y) ρ
  have openD : ∀ g, IsOpen (D g) :=
    fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have eq : fits f h ρ T = ⋃ g, ({g} : Set Γ) ×ˢ (f g ⁻¹' D g) := by
    ext ⟨g,y⟩
    simp [D,fits,mem_ball]
  rw [eq]
  exact MeasurableSet.iUnion fun g =>
    (measurableSet_singleton _).prod (mf g (openD g).measurableSet)

variable (s : Probe.Sampling μ P γ ν β) (O : Cells Ω₀) (R : Set Ω₀) (code : Ω₀ → X)
    (f : X → Γ → Y → ℂ)

def Reports (ρ : ℝ) : Prop :=
  ∀ z ∈ R, ∀ w ∈ R, w ∈ O.atPoint z →
    (s.sample w).1 = (s.sample z).1 ∧
    dist (f (code z) (s.sample z).1 (s.sample z).2)
      (f (code w) (s.sample w).1 (s.sample w).2) < ρ

variable [IsFiniteMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    [Fintype Γ] [MeasurableSingletonClass Γ]

theorem false_mass (stable : Stable P R) (known : Indexing P code)
    (read : Reports s O R code f ρ) (meas : ∀ i g, Measurable (f i g))
    (i : X) (T : Set (Γ × Y)) (z : Ω₀) (inside : z ∈ R)
    (nn : 0 ≤ ε) (lists : s.screen.compatible (fits (f (code z)) (f i) ρ T) ε) :
    μ.real (s.accept O R code i T ∩ P.atPoint z) ≤ ε * μ.real (P.atPoint z) := by
  have low := s.screen.false_mass (ν := ν) nn s.measurable_mark
    (fits_meas (meas (code z)) (f i) T) lists
  have cost := mul_le_mul_of_nonneg_right low
    (show 0 ≤ μ.real (P.atPoint z) from measureReal_nonneg)
  rw [← s.law z _ ((fits_meas (meas (code z)) (f i) T).diff s.measurable_mark)] at cost
  refine (measureReal_mono ?_).trans cost
  rintro u ⟨⟨⟨w,link,live,proposed,tail⟩,light⟩,same⟩
  obtain ⟨first,close⟩ := read u (stable z inside same) w live link
  refine ⟨⟨⟨(s.sample w).2,?_,?_⟩,light⟩,same⟩
  · rw [← first]
    exact tail
  rw [known z u same,proposed,first] at close
  exact close

end Lens

end CutOverlaps.History.Sets
