import ConditionalPowers.OriginalReturnPlacedFormula

/-! The variational expression and the plane-cover hypothesis depend
only on the analytic observation on its open domain. A Borel extension
by zero removes any measurability requirement outside that domain. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Sources F} {G H : F → Y} {O : Set F}

theorem Test.rank_congr (P : S.Test) (ou : IsOpen O) (eq : EqOn G H O) :
    P.rank O G = P.rank O H := by
  apply congrArg sSup
  apply Set.image_congr
  intro x hx
  have e : G =ᶠ[𝓝 x] H := by
    filter_upwards [ou.mem_nhds hx] with y hy
    exact eq hy
  rw [e.fderiv_eq]

theorem Axes.value_congr (A : S.Axes) (ou : IsOpen O) (eq : EqOn G H O) :
    A.value O G = A.value O H := by
  have e (B : S.Family S.labels) : A.atTest O G B = A.atTest O H B := by
    funext P
    unfold atTest
    rw [P.rank_congr ou eq]
  unfold value price
  simp_rw [e]

theorem PlaneCover.congr (cover : S.PlaneCover O G) (ou : IsOpen O) (eq : EqOn G H O) :
    S.PlaneCover O H := by
  intro K compact inside
  obtain ⟨M,c⟩ := cover K compact inside
  refine ⟨M,?_⟩
  intro P y t ht
  obtain ⟨n,z,hn,h⟩ := c P y t ht
  refine ⟨n,z,?_,?_⟩
  · rwa [← P.rank_congr ou eq]
  · intro w hw pw
    rw [← eq (inside hw)]
    exact h w hw pw

end ConditionalPowers.OriginalReturnProducts.Sources
