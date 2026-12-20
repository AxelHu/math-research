import ConditionalPowers.OriginalReturnLocalBox
import ConditionalPowers.OriginalReturnVariational
import ConditionalPowers.OriginalReturnCanonicalAxes

/-! The original set applications with the variational expression
computed on synchronized return families. The branch inputs are the
tame plane cover, exact projected laws, and Section 2 data on the
placed systems. Both the scalar supremum and the local box bounds
are now conclusions. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnCarrier OriginalCountablePlanes OriginalPlaneSetPassage
open OriginalReturnClass

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

variable {S : Sources F}
variable [StandardBorelSpace Y] [HasBesicovitchCovering Y]
  [MeasurableSpace (Y →L[ℝ] Y)] [BorelSpace (Y →L[ℝ] Y)]

theorem Axes.sets (A : S.Axes) (exactness : A.Exact)
    {k m a n j : ℕ} (hk : 0 < k) (basis : Module.Basis (Fin m) ℝ Y)
    {f : (Fin a → Y) → (Fin n → Y) → Fin j → ℝ} (order : OriginalOrderedEdges.Order a k f)
    {O : Set F} (ou : IsOpen O) (conn : IsPreconnected O) (hit : (S.X ∩ O).Nonempty)
    {G : F → Y} (mg : Measurable G) (an : AnalyticOnNhd ℝ G O)
    (cover : S.PlaneCover O G) (big : (k : ℝ) < A.value O G)
    (data : ∀ w : S.Tuple, S.Fits S.labels O w → ∀ B, S.Admissible B →
      SectionData (unit (B.realized w).member) O G k (A.price O G B)) :
    let t := A.value O G
    let Y₀ := G '' (S.X ∩ O)
    let P := {p ∈ OriginalGraphSetPass.tuples a Y₀ |
      Injective p ∧ OriginalGraphSetPass.SetLaw Y₀ t (f p)}
    (∀ n : ℕ, dimH (OriginalGraphSetPass.tuples n Y₀) = ENNReal.ofReal (n*t)) ∧
    OriginalFamilyApplications.Total k m (OriginalGenericRank.value G O) t
      (SetLaw Y₀ (ENNReal.ofReal (t-k))) ∧
    dimH P = ENNReal.ofReal (a*t) ∧ P.Nonempty :=
  S.restricted_sets hk basis order ou conn hit mg an
    (A.price O G) big (A.value_lub O G exactness)
    (fun _ compact inside => A.local_box exactness ou compact inside an cover) data

end ConditionalPowers.OriginalReturnProducts.Sources
