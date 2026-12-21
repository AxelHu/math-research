import CutOverlaps.Realization
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Derivatives are taken on actual compositions at the coded
point. The coding relation and strict contractions imply the
point is a measurable function of the nonnegative coordinates. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Components Phase

variable {A 𝕜 K : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J} {l : ℕ}
    (s : Presentation r.inner K)

theorem point_future (x y : Path A) (eq : ∀ i, 0 ≤ i → x i = y i) :
    s.point x = s.point y := by
  apply dist_le_zero.mp
  have near : s.coding.within x y 0 := by
    intro i
    rw [s.coding.future x y eq,sub_self,abs_zero]
  simpa using s.lower x y _ le_rfl near

variable [Nonempty A]

def slope (g : A → 𝕜 → 𝕜) (G : Word A l) := deriv (composeMaps g l (extend G))

def scaled (g : A → 𝕜 → 𝕜) (rank : Word A l → ℕ) (G : Word A l) (y : 𝕜) :=
  (2:𝕜)^(rank G) * slope g G y

variable [Fintype A] [MeasurableSingletonClass A] [CompactSpace I]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem coded_measurable : Measurable (fun y => (s.point y:𝕜)) := by
  let x₀ := s.point (fun _ => Classical.arbitrary A)
  let u : ℕ → Path A → 𝕜 := fun n y => ((multiply r.inner n y).map x₀).val
  apply measurable_of_tendsto_metrizable (f := u)
  · intro n E _
    have eq : u n ⁻¹' E =
        prefixEvent (fun w : Word A n => ((point r.inner n w).map x₀).val ∈ E) := by
      ext y
      change ((multiply r.inner n y).map x₀).val ∈ E ↔
        ((point r.inner n (block 0 n y)).map x₀).val ∈ E
      rw [point_eq]
    rw [eq]
    exact prefix_measurable _
  refine tendsto_pi_nhds.mpr fun y => Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [r.shrinking.uniform pos] with n h
  have le := h y x₀ (s.point (shift n y))
  rw [s.word] at le
  exact le

theorem slope_measurable [CompleteSpace 𝕜] (G : Word A l) :
    Measurable (fun y => slope g G (s.point y)) :=
  (measurable_deriv _).comp (coded_measurable s)

end CutOverlaps.Angles
