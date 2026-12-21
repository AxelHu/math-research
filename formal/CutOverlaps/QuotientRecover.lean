import CutOverlaps.QuotientFrames

/-! Uniform diameter of a reconstructed cell under a moving basis. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Finset
variable {K I : Type*} [Fintype K] [Fintype I] {V : Plane K}
    {v w : I → Space K} {δ : ℝ}

variable {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable (R : DualRows V v) (U : Change V v w δ)

def cross := (perpendicular V).comp U.back

def dualRead : Raster (Path A) I where
  value x i := R.coord i (U.back (Natural.code r norm x))
  meas i := (R.coord i).continuous.measurable.comp
    (U.back.continuous.measurable.comp (Natural.measurable r norm))
  bound := by
    refine ⟨R.weight*2,?_⟩
    intro x i
    rw [←Real.norm_eq_abs]
    exact ((R.coord i).le_opNorm _).trans (mul_le_mul (R.coord_le _) ((U.back.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (code_bound r norm _)).trans U.small))
      (norm_nonneg _) R.weight_nn)

def extentFull (K I : Type*) [Fintype K] [Fintype I] (M : ℝ) :=
  2*(extent K + Fintype.card I + 1)*M

theorem recover_box (unit : ∀ i, ‖v i‖ = 1) {M : ℝ} (mp : 0 < M)
    {k : ℕ} (x y : Path A)
    (eq : y ∈ ((dualRead r norm R U).full
      ((transverse r norm (cross U)).cells k M univ) M k).atPoint x) :
    dist (Natural.code r norm y) (Natural.code r norm x) ≤ extentFull K I M * period k := by
  let z := Natural.code r norm y - Natural.code r norm x
  have co (i) : |R.coord i (U.back z)| ≤ M * period k := by
    unfold z
    rw [map_sub,map_sub]
    exact (dualRead r norm R U).close mp eq.2 i (mem_univ _)
  have transv : ‖perpendicular V (U.back z)‖ ≤ extent K * (M*period k) := by
    have h := transverse_near r norm mp eq.1
    unfold shadow cross at h
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,dist_eq_norm,
      ←map_sub,←map_sub] at h
    exact h
  rw [dist_eq_norm]
  refine (U.lower z).trans ?_
  have h := R.reconstruct unit transv co
  unfold extentFull
  linarith only [h,mul_pos mp (period_pos k)]

end CutOverlaps.Dictionary.Past.Quotient
