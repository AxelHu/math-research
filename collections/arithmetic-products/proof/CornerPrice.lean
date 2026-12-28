import CornerLevels

/-!
# A finite open-cover price

One may compute the infimum with open balls of any radii. We only
need a lower bound, so no regularity of Hausdorff content is required.
-/

noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

structure Tent where
  Idx : Type
  finite : Fintype Idx
  center : Idx → ℝ
  radius : Idx → ℝ
  pos : ∀ i, 0 < radius i

attribute [instance] Tent.finite

namespace Tent

def region (U : Tent) : Set ℝ := ⋃ i, ball (U.center i) (U.radius i)
def cost (U : Tent) (s : ℝ) := ∑ i, (2 * U.radius i) ^ s

theorem isOpen_region (U : Tent) : IsOpen U.region := isOpen_iUnion fun _ => isOpen_ball

theorem cost_nonneg (U : Tent) (s : ℝ) : 0 ≤ U.cost s := by
  exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (by linarith [U.pos i]) _)

def join (U V : Tent) : Tent where
  Idx := U.Idx ⊕ V.Idx
  finite := inferInstance
  center := Sum.elim U.center V.center
  radius := Sum.elim U.radius V.radius
  pos := Sum.rec U.pos V.pos

theorem region_join (U V : Tent) : (U.join V).region = U.region ∪ V.region := by
  simp only [region,join,iUnion_sum,Sum.elim_inl,Sum.elim_inr]

theorem cost_join (U V : Tent) (s : ℝ) :
    (U.join V).cost s = U.cost s + V.cost s := by
  change (∑ i : U.Idx ⊕ V.Idx, (2 * Sum.elim U.radius V.radius i) ^ s) = _
  rw [Fintype.sum_sum_type]
  rfl

variable {I : Type} [Fintype I] {r : ℝ}

def copies (U : Tent) (b : I → ℝ) (hr : 0 < r) : Tent where
  Idx := I × U.Idx
  finite := inferInstance
  center z := b z.1 + r * U.center z.2
  radius z := r * U.radius z.2
  pos _ := mul_pos hr (U.pos _)

theorem copy_mem (U : Tent) (b : I → ℝ) (hr : 0 < r) (i : I) {x : ℝ}
    (hx : x ∈ U.region) : b i + r*x ∈ (U.copies b hr).region := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨(i,j),?_⟩
  change dist (b i + r*x) (b i + r*U.center j) < r*U.radius j
  rw [Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hr,← Real.dist_eq]
  exact mul_lt_mul_of_pos_left hj hr

theorem cost_copies (U : Tent) (b : I → ℝ) (hr : 0 < r) (s : ℝ) :
    (U.copies b hr).cost s = Fintype.card I * (r^s * U.cost s) := by
  change (∑ z : I × U.Idx, (2 * (r * U.radius z.2)) ^ s) = _
  rw [Fintype.sum_prod_type]
  have he (i : U.Idx) : (2 * (r * U.radius i)) ^ s = r ^ s * (2 * U.radius i) ^ s := by
    rw [mul_left_comm,Real.mul_rpow hr.le (by linarith [U.pos i])]
  simp_rw [he,← Finset.mul_sum]
  simp [cost]
  ring

def prices (s : ℝ) (E : Set ℝ) : Set ℝ := {z | ∃ U : Tent, E ⊆ U.region ∧ z = U.cost s}
def value (s : ℝ) (E : Set ℝ) := sInf (prices s E)

theorem bdd (s : ℝ) (E : Set ℝ) : BddBelow (prices s E) := by
  refine ⟨0,?_⟩
  rintro _ ⟨U,_,rfl⟩
  exact U.cost_nonneg _

theorem exists_cover {E : Set ℝ} (hE : IsCompact E) (s : ℝ) : (prices s E).Nonempty := by
  obtain ⟨r,hr⟩ := hE.isBounded.subset_ball 0
  let U : Tent := ⟨Unit,inferInstance,fun _ => 0,fun _ => max r 1,
    fun _ => one_pos.trans_le (le_max_right _ _)⟩
  exact ⟨_,U,fun _ hx => mem_iUnion.mpr ⟨(),ball_subset_ball (le_max_left r 1) (hr hx)⟩,rfl⟩

theorem lower {E : Set ℝ} {U : Tent} (s : ℝ) (h : E ⊆ U.region) :
    value s E ≤ U.cost s := csInf_le (bdd _ _) ⟨U,h,rfl⟩

theorem near {E : Set ℝ} (hE : IsCompact E) {s z : ℝ} (hz : value s E < z) :
    ∃ U : Tent, E ⊆ U.region ∧ U.cost s < z := by
  obtain ⟨_,⟨U,hU,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (exists_cover hE s) hz
  exact ⟨U,hU,hu⟩

theorem positive {E : Set ℝ} (hE : IsCompact E) {s : ℝ} {A : ℝ≥0∞}
    (h : 0 < A) (bound : ∀ U : Tent, E ⊆ U.region → A ≤ ENNReal.ofReal (U.cost s)) :
    0 < value s E := by
  obtain ⟨z,hz,hz'⟩ := exists_between h
  have hz₀ : z ≠ ⊤ := hz'.trans_le le_top |>.ne
  refine (ENNReal.toReal_pos hz.ne' hz₀).trans_le (le_csInf (exists_cover hE s) ?_)
  rintro _ ⟨U,hU,rfl⟩
  simpa only [ENNReal.toReal_ofReal (U.cost_nonneg s)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (hz'.le.trans (bound U hU))

end Tent
end CornerProjection
