import ConditionalPowers.OriginalReturnSetValue
import ConditionalPowers.OriginalReturnBoxLimit

/-! The common Hausdorff and box dimension when the analytic domain
contains the original attractor. The limit is for least cover numbers,
not just one choice of covers along a subsequence. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalReturnInformation OriginalReturnClass

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

variable {S : Sources F}
namespace Axes
variable (A : S.Axes)

theorem box_value (sep : S.Separated) (exactness : A.Exact) (formula : A.Formula Y)
    {O : Set F} (ou : IsOpen O) (conn : IsPreconnected O) (inside : S.X ⊆ O)
    {G : F → Y} (an : AnalyticOnNhd ℝ G O) (cover : S.PlaneCover O G) :
    let X := G '' S.X
    let d := A.value O G
    dimH X = ENNReal.ofReal d ∧
      Tendsto (fun m : ℕ => Real.log (meshCount X m) / (m*Real.log 2)) atTop (𝓝 d) := by
  let z : S.Product := fun i => RealStopGeometry.eval (S.arm i).E
    (fun a _ => (S.arm i).pad a)
  have hx : S.e z ∈ S.X := ⟨z,fun i => mem_range_self _,rfl⟩
  have h := A.set_value sep exactness formula ou conn ⟨_,hx,inside hx⟩ an cover
  have eq := h.1
  have box := h.2.2 inside
  rw [inter_eq_self_of_subset_left inside] at eq box
  refine ⟨eq,mesh_limit box ?_⟩
  rw [eq]
  rw [← ENNReal.ofReal_coe_nnreal]
  exact le_rfl

theorem affine_limit (sep : S.Separated) (exactness : A.Exact) (formula : A.Formula Y)
    (L : F →L[ℝ] Y) (v : Y) :
    let G := fun x => L x + v
    let X := G '' S.X
    let d := A.value Set.univ G
    dimH X = ENNReal.ofReal d ∧
      Tendsto (fun m : ℕ => Real.log (meshCount X m) / (m*Real.log 2)) atTop (𝓝 d) :=
  A.box_value sep exactness formula isOpen_univ isPreconnected_univ (subset_univ _)
    (fun x _ => (L.analyticAt x).add analyticAt_const) (S.affine_cover Set.univ L v)

end Axes
end ConditionalPowers.OriginalReturnProducts.Sources
