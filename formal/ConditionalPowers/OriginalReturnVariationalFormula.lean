import ConditionalPowers.OriginalReturnMinimum
import ConditionalPowers.OriginalReturnBoxValue

/-! The attractor formula in supremum-of-minima form. None of the
test spaces, minimizing families or cover sequences are inputs. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalReturnInformation

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

variable {S : Sources F}
namespace Axes
variable (A : S.Axes)

theorem variational (sep : S.Separated) (regular : A.Regular) (formula : A.Formula Y)
    {O : Set F} (ou : IsOpen O) (conn : IsPreconnected O) (hit : (S.X ∩ O).Nonempty)
    {G : F → Y} (an : AnalyticOnNhd ℝ G O) (cover : S.PlaneCover O G) :
    let X := G '' (S.X ∩ O)
    let d := A.value O G
    (∀ B : S.Family S.labels, S.Admissible B →
       IsLeast (range (A.atTest O G B)) (A.price O G B)) ∧
    IsLUB (A.price O G '' {B | S.Admissible B}) d ∧
    dimH X = ENNReal.ofReal d ∧
    (∀ n : ℕ, dimH (OriginalGraphSetPass.tuples n X) = ENNReal.ofReal (n*d)) ∧
    (S.X ⊆ O →
      Tendsto (fun m : ℕ => Real.log (meshCount X m) / (m*Real.log 2)) atTop (𝓝 d)) := by
  have exactness := A.regular_exact regular
  have h := A.set_value sep exactness formula ou conn hit an cover
  refine ⟨fun _ ok => A.minimum regular ok (hit.mono inter_subset_right) G,
    A.value_lub O G exactness,h.1,h.2.1,?_⟩
  intro all
  apply mesh_limit (h.2.2 all)
  rw [h.1,← ENNReal.ofReal_coe_nnreal]
  exact le_rfl

end Axes
end ConditionalPowers.OriginalReturnProducts.Sources
