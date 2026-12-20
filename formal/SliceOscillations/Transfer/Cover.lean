import SliceOscillations.Transfer.Affine

/-! Approximate a compact incidence graph from outside by a finite
union of rectangles. The offset intervals are closed and may overlap. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Cover

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine

def Box (B : Set Space) : Prop :=
  ∃ A : Set Torus, IsCompact A ∧ ∃ l u : ℝ, B = A ×ˢ Icc l u

theorem Box.compact {B : Set Space} (b : Box B) : IsCompact B := by
  obtain ⟨A,h,l,u,rfl⟩ := b
  exact h.prod isCompact_Icc

theorem Box.inter {B C : Set Space} (b : Box B) (c : Box C) : Box (B ∩ C) := by
  obtain ⟨A,h,l,u,rfl⟩ := b
  obtain ⟨D,k,a,d,rfl⟩ := c
  exact ⟨A ∩ D,h.inter k,_,_,by rw [prod_inter_prod,Icc_inter_Icc]⟩

theorem Box.disk (z : Space) (d : ℝ) : Box (closedBall z d) := by
  refine ⟨closedBall z.1 d,isCompact_closedBall _ _,z.2-d,z.2+d,?_⟩
  rw [← Real.closedBall_eq_Icc,closedBall_prod_same]

theorem compact_union {ι : Type*} (J : Finset ι) (B : ι → Set Space)
    (h : ∀ i, Box (B i)) : IsCompact (⋃ i ∈ J, B i) :=
  J.finite_toSet.isCompact_biUnion (fun i _ => (h i).compact)

theorem cover {K : Set Space} (c : IsCompact K) {ε : ℝ} (p : 0 < ε) :
    ∃ (J : Finset K) (B : K → Set Space), (∀ i, Box (B i)) ∧
      K ⊆ ⋃ i ∈ J, B i ∧ area.real ((⋃ i ∈ J, B i) \ K) < ε := by
  have f : area K ≠ ∞ := c.measure_lt_top.ne
  obtain ⟨U,sub,op,_,small⟩ :=
    c.measurableSet.exists_isOpen_diff_lt f (ENNReal.ofReal_pos.mpr p).ne'
  obtain ⟨d,hd,inside⟩ := c.exists_thickening_subset_open op sub
  have all : K ⊆ ⋃ i : K, ball i.val (d/2) := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos hd)⟩
  obtain ⟨J,h⟩ := c.elim_finite_subcover _ (fun _ => isOpen_ball) all
  let B := fun i : K => closedBall i.val (d/2)
  have under : (⋃ i ∈ J, B i) ⊆ U := by
    refine iUnion₂_subset fun i _ z hz => inside (mem_thickening_iff.mpr ⟨i,i.property,?_⟩)
    exact (mem_closedBall.mp hz).trans_lt (half_lt_self hd)
  refine ⟨J,B,fun i => Box.disk _ _,h.trans ?_,?_⟩
  · exact iUnion₂_mono fun _ _ => ball_subset_closedBall
  have b : area ((⋃ i ∈ J, B i) \ K) < ENNReal.ofReal ε :=
    (measure_mono (diff_subset_diff_left under)).trans_lt small
  exact (ENNReal.toReal_lt_toReal (ne_top_of_lt b) ENNReal.ofReal_ne_top).mpr b |>.trans_eq
    (ENNReal.toReal_ofReal p.le)

end SliceOscillations.Transfer.Cover
