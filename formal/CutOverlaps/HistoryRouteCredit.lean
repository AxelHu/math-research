import CutOverlaps.HistoryRouteLive
import CutOverlaps.HistoryRoutePath
import CutOverlaps.HistoryRouteUniform

/-! The sum of posterior costs is paid by the entropy of the
record. Uniformity of the current marker suffices. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Route
open Cells

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} {Y P : Cells Ω}
variable {E J : Type*} {s : ℕ}
variable [Fintype Ω] [MeasurableSingletonClass Ω]

theorem telescope {i : Ω → Fin s} {r : Ω → X} (fair : Uniform μ i r)
    (a : X → ℕ → ℝ) :
    (s:ℝ) * ((∫ w, a (r w) (i w) ∂μ) - ∫ w, a (r w) ((i w).val+1) ∂μ) =
      (∫ w, a (r w) 0 ∂μ) - ∫ w, a (r w) s ∂μ := by
  rw [←integral_sub Integrable.of_finite Integrable.of_finite,
    fair (fun x j => a x j - a x (j.val+1)),
    ←integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun j => a (r w) j - a (r w) (j+1)) s]
  exact Finset.sum_range_sub' (a (r w)) s

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    {e : E → ℕ → X → X → Prop} {R : E → X → J}
    {i : Ω → Fin s} {x : Ω → X} {c : Ω → E}

theorem credit (η : Measure X) [IsProbabilityMeasure η]
    (positive : ∀ᵐ w ∂μ, 0 < η.real {x w})
    (fair : Uniform μ i (fun w => (c w,x w)))
    (loop : ∀ a j, j < s → ∀ y, e a j y y)
    (decoder : ∀ a, Endpoints (e a) (R a) s)
    (report : ∀ w v, v ∈ P.atPoint w →
      i v = i w ∧ c v = c w ∧ e (c w) (i w) (x v) (x w))
    (label : ∀ w v, v ∈ P.atPoint w → R (c w) (x w) = R (c w) (x v) → v ∈ Y.atPoint w) :
    s * entropy μ univ Y P ≤ ∫ w, bits (η.real {x w}) ∂μ := by
  let a (t : E × X) (j : ℕ) := bits (η.real (sources (e t.1) j t.2))
  let u (w : Ω) := sources (e (c w)) (i w) (x w)
  let v (w : Ω) := sources (e (c w)) ((i w).val+1) (x w)
  let B := {w | 0 < η.real {x w}}
  have live : ∀ᵐ w ∂μ, w ∈ B := positive
  have price : entropy μ B Y P ≤
      (∫ w in B, bits (η.real (u w)) ∂μ) - ∫ w in B, bits (η.real (v w)) ∂μ := by
    refine capacity η (Set.to_countable B).measurableSet Integrable.of_finite Integrable.of_finite ?_ ?_ ?_
    · intro w hw
      exact (show 0 < η.real {x w} from hw).trans_le (measureReal_mono
        (singleton_subset_iff.mpr (self (loop _) (i w).isLt.le _)))
    · intro w _ y _ hy
      obtain ⟨j,b,edge⟩ := report w y hy
      unfold u v
      rw [j,b]
      exact advance (loop _) edge (i w).isLt
    intro w _ y _ hy join
    obtain ⟨j,b,edge⟩ := report w y hy
    unfold u at join
    rw [j,b] at join
    exact label w y hy (split (loop _) (decoder _)
      (loop _ _ (i w).isLt _) edge (i w).isLt join)
  rw [live_entropy live,Measure.restrict_eq_self_of_ae_mem live] at price
  refine (mul_le_mul_of_nonneg_left price (Nat.cast_nonneg s)).trans ?_
  refine (telescope fair a).trans_le ?_
  have nn : 0 ≤ ∫ w, a (c w,x w) s ∂μ :=
    integral_nonneg (fun _ => bits_nonneg measureReal_nonneg
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ))
  refine (sub_le_self _ nn).trans_eq ?_
  simp only [a,initial]

end CutOverlaps.History.Route
