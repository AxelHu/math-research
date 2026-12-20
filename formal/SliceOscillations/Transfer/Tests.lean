import SliceOscillations.Transfer.Sections
import SliceOscillations.Transfer.Cover
import SliceOscillations.Averages.Intervals

/-! A moving angular test is permitted. Only its boundedness is used.
The offset interval is fixed on each rectangle. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Tests

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Hopf Sections Cover
open Averages Intervals

def Good (z : Space) : Prop := Intervals.Law (e z.1) z.2

def Model (A : Set Space) : Prop :=
  ∀ z, Good z → Tendsto (fun n => D A n z) atTop (𝓝 0)

theorem count (A : Set Space) (z : Space) {n : ℕ} (F : Finset (Word n))
    (h : ∀ w, w ∈ F ↔ takeWord w z ∈ A) :
    S n (ind A) z = (125/169:ℝ)^n * F.card := by
  classical
  have eq : F = Finset.univ.filter (fun w => takeWord w z ∈ A) := by
    ext w
    simp [h]
  rw [eq,formula]
  simp only [ind,Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem inverse (v : Circle) {n : ℕ} (w : Word n) (y : ℝ) :
    Branches.inverse v w y = OffsetCount.address v y w := by
  rw [Branches.inverse,OffsetCount.address,OffsetCount.base,radius,div_inv_eq_mul,mul_comm]

theorem box_count (z : Space) (l u : ℝ) (n : ℕ) :
    S n (ind (strip (Icc l u))) z = Offsets.interval (e z.1) z.2 l u n := by
  unfold Offsets.interval OffsetCount.mass
  refine count _ _ _ fun w => ?_
  simp only [Offsets.selected_iff,takeWord,strip,mem_prod,mem_univ,true_and,inverse]

theorem strip_limit {z : Space} (h : Good z) {l u : ℝ} (p : l ≤ u) :
    Tendsto (fun n => S n (ind (strip (Icc l u))) z) atTop
      (𝓝 ((u-l) * Offsets.density (e z.1) z.2)) := by
  simp_rw [box_count]
  exact h l u p

theorem unit_limit {z : Space} (h : Good z) :
    Tendsto (fun n => S n (ind ref) z) atTop (𝓝 (Offsets.density (e z.1) z.2)) := by
  simpa only [ref,sub_zero,one_mul] using strip_limit h (by norm_num : (0:ℝ) ≤ 1)

theorem empty : Model ∅ := by
  intro z _
  simp [D,width,ind,formula]

theorem rectangle {B : Set Space} (b : Box B) : Model B := by
  classical
  obtain ⟨A,_,l,u,rfl⟩ := b
  by_cases p : l ≤ u
  swap
  · rw [Icc_eq_empty p,prod_empty]
    exact empty
  intro z h
  let r (n : ℕ) := S n (ind (strip (Icc l u))) z - (u-l) * S n (ind ref) z
  have t : Tendsto r atTop (𝓝 0) := by
    simpa only [sub_self] using (strip_limit h p).sub ((unit_limit h).const_mul (u-l))
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp t)
  · by_cases a : turn z.1 n ∈ A
    · have e : Prod.mk (turn z.1 n) ⁻¹' (A ×ˢ Icc l u) = Icc l u := by
        ext y
        simp [a]
      unfold D width r
      rw [e,Real.volume_real_Icc_of_le p,formula,formula n (ind (strip _))]
      simp only [takeWord,ind,strip,Set.indicator,mem_prod,mem_univ,a,true_and]
      exact le_refl _
    have e : Prod.mk (turn z.1 n) ⁻¹' (A ×ˢ Icc l u) = ∅ := by
      ext y
      simp [a]
    unfold D width
    rw [e,formula]
    simp [takeWord,ind,Set.indicator,a]

end SliceOscillations.Transfer.Tests
