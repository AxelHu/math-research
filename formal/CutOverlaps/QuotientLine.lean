import CutOverlaps.QuotientThin

/-! Two readings at a fixed direction recover the coding point:
its orthogonal projection and the coefficient in the missing line. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Cells Finset

theorem cost_joint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (mg : MeasurableSet G) (P Q : Cells Ω) :
    cost μ G (P.pair Q) ≤ cost μ G P + cost μ G Q := by
  have le : P.refines (blank Ω) := fun _ => by rw [blank_at]; exact Set.subset_univ _
  have bound := entropy_mono μ mg Q le
  have eq := cost_pair μ G (blank Ω) Q
  rw [pair_unit] at eq
  have nn : 0 ≤ cost μ G (blank Ω) := by
    rw [cost_sum μ mg]
    exact sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg
      (bits_nonneg measureReal_nonneg
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
  rw [cost_pair]
  linarith only [bound,eq,nn]

variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem code_bound (x : Path A) : ‖Natural.code r norm x‖ ≤ 1 :=
  le_of_tendsto (Natural.tends r norm x).norm
    (Eventually.of_forall fun n => Layout.unit s c norm n x)

variable (u : Axis K)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem axial_bound (x : Path A) : |⟪u.val,Natural.code r norm x⟫| ≤ 1 := by
  rw [←Real.norm_eq_abs]
  apply (norm_inner_le_norm (𝕜 := ℝ) u.val (Natural.code r norm x)).trans
  rw [u.property,one_mul]
  exact code_bound r norm x

def axial : Raster (Path A) Unit where
  value x _ := ⟪u.val,Natural.code r norm x⟫
  meas _ := (show Continuous (fun z : Space K => ⟪u.val,z⟫) by fun_prop).measurable.comp
    (Natural.measurable r norm)
  bound := ⟨1,fun x _ => axial_bound r norm u x⟩

def lateral : Raster (Path A) K where
  value x i := sight r norm u.val x i
  meas i := (by fun_prop : Measurable (fun z : Space K => z i)).comp (visible r norm _)
  bound := ⟨2,fun x i => (PiLp.norm_apply_le (sight r norm u.val x) i).trans
    (observed_bound r norm (⟨u.val,Or.inr u.property⟩ : Mode K) x)⟩

theorem recover_line {k : ℕ} {M : ℝ} (mp : 0 < M) (x y : Path A)
    (same : y ∈ (((lateral r norm u).cells k M univ).pair
      ((axial r norm u).cells k M univ)).atPoint x) :
    dist (Natural.code r norm y) (Natural.code r norm x) ≤
      ((extent K+1)*M)*period k := by
  have b := (axial r norm u).close mp same.2 () (mem_univ _)
  have e := extent_bound (x := sight r norm u.val y) (y := sight r norm u.val x)
    (mul_nonneg mp.le (period_pos k).le)
    (fun i => (lateral r norm u).close mp same.1 i (mem_univ _))
  change |⟪u.val,Natural.code r norm y⟫ - ⟪u.val,Natural.code r norm x⟫| ≤ _ at b
  have eq : Natural.code r norm y - Natural.code r norm x =
      (sight r norm u.val y - sight r norm u.val x) +
      (⟪u.val,Natural.code r norm y⟫ - ⟪u.val,Natural.code r norm x⟫) • u.val := by
    unfold sight project
    rw [sub_smul]
    abel
  rw [dist_eq_norm,eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,u.property,mul_one,←dist_eq_norm]
  linarith only [e,b]

end CutOverlaps.Dictionary.Past.Quotient
