import DistinctPressure.DirectJet
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.Constructions

noncomputable section

open Set Filter
open scoped Topology

namespace DistinctPressure

/-- A coordinate and its chosen local inverse along the base set. Neither
global univalence nor analytic continuation outside those germs is used. -/
structure MarkerChart (K : Set ℝ) where
  C : ℝ → ℝ
  L : ℝ → ℝ
  analytic : ∀ x ∈ K, AnalyticAt ℝ C x
  invAnalytic : ∀ x ∈ K, AnalyticAt ℝ L (C x)
  leftGerm : ∀ x ∈ K, L ∘ C =ᶠ[𝓝 x] id

variable {K : Set ℝ}

theorem MarkerChart.left (a : MarkerChart K) {x : ℝ} (hx : x ∈ K) :
    a.L (a.C x) = x :=
  (a.leftGerm x hx).eq_of_nhds

theorem MarkerChart.deriv_mul (a : MarkerChart K) {x : ℝ} (hx : x ∈ K) :
    deriv a.L (a.C x) * deriv a.C x = 1 := by
  have h := (a.invAnalytic x hx).differentiableAt.hasDerivAt.comp x
    (a.analytic x hx).differentiableAt.hasDerivAt
  rw [← h.deriv, (a.leftGerm x hx).deriv_eq, deriv_id]

variable {I J : Type*} [Fintype J]

/-- Coefficients record increments from the identity polynomial. The list
is in outermost-first order. -/
def markerProduct (a : I → MarkerChart K) (d : J → ℕ) :
    List I → ℝ × (I × J → ℝ) → ℝ
  | [], z => z.1
  | i :: l, z =>
    let y := (a i).C (markerProduct a d l z)
    (a i).L (y + ∑ j, z.2 (i,j) * y ^ d j)

theorem markerProduct_zero (a : I → MarkerChart K) (d : J → ℕ) (l : List I)
    {x : ℝ} (hx : x ∈ K) : markerProduct a d l (x, 0) = x := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [markerProduct, ih, (a i).left hx]

theorem markerProduct_analytic [Fintype I] (a : I → MarkerChart K) (d : J → ℕ) (l : List I)
    {x : ℝ} (hx : x ∈ K) : AnalyticAt ℝ (markerProduct a d l) (x, 0) := by
  induction l with
  | nil => exact (ContinuousLinearMap.fst ℝ ℝ (I × J → ℝ)).analyticAt _
  | cons i l ih =>
    let y := (a i).C ∘ markerProduct a d l
    have hy : AnalyticAt ℝ y (x, 0) :=
      ((a i).analytic x hx).comp_of_eq ih (markerProduct_zero a d l hx)
    have hsum : AnalyticAt ℝ
        (fun z : ℝ × (I × J → ℝ) => ∑ j, z.2 (i,j) * y z ^ d j) (x, 0) := by
      apply Finset.analyticAt_fun_sum
      intro j _
      let π : (I × J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (i,j)
      exact ((π.comp (ContinuousLinearMap.snd ℝ ℝ _)).analyticAt _).mul (hy.pow (d j))
    exact ((a i).invAnalytic x hx).comp_of_eq (hy.add hsum)
      (by simp [markerProduct_zero a d l hx])

end DistinctPressure
