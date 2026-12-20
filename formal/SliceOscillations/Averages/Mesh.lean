import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An elementary outer cover of a compact subset of the line.
The open buffer is stable under perturbation. The closed mesh intervals
have disjoint half-open versions, so their lengths add without loss. -/

noncomputable section
set_option maxHeartbeats 360000
namespace SliceOscillations.Averages.Mesh

open MeasureTheory Measure Function Real Set Filter Topology Metric
open scoped NNReal ENNReal

def node (h : ℝ) (i : ℤ) := (i:ℝ)*h

def block (h : ℝ) (i : ℤ) := Icc (node h i) (node h (i+1))

def band (h : ℝ) (i : ℤ) := Ioo (node h (i-1)) (node h (i+1))

theorem width (h : ℝ) (i : ℤ) : node h (i+1) - node h i = h := by
  simp only [node,Int.cast_add,Int.cast_one]
  ring

theorem step {h : ℝ} (hh : 0 < h) (i : ℤ) : node h i ≤ node h (i+1) :=
  sub_nonneg.mp ((le_of_lt hh).trans_eq (width h i).symm)

theorem choose {h : ℝ} (hh : 0 < h) (x : ℝ) : ∃ i, x ∈ band h i := by
  let i := ⌊x/h+1/2⌋
  have lo : (i:ℝ)-1 < x/h := by
    have a : (i:ℝ) ≤ x/h+1/2 := Int.floor_le _
    linarith
  have hi : x/h < (i:ℝ)+1 := by
    have b : x/h+1/2 < (i:ℝ)+1 := Int.lt_floor_add_one _
    linarith
  refine ⟨i,?_⟩
  simp only [band,node,mem_Ioo,Int.cast_add,Int.cast_sub,Int.cast_one]
  exact ⟨(lt_div_iff₀ hh).mp lo,(div_lt_iff₀ hh).mp hi⟩

theorem small {U S : Set ℝ} {h : ℝ} (hh : 0 < h) (hs : thickening (3*h) S ⊆ U)
    {x : ℝ} (hx : x ∈ S) {i : ℤ} (hi : x ∈ band h i) :
    block h (i-1) ⊆ U ∧ block h i ⊆ U := by
  have a := width h (i-1)
  rw [sub_add_cancel] at a
  have b := width h i
  have c : Icc (node h (i-1)) (node h (i+1)) ⊆ U := by
    intro y hy
    refine hs (mem_thickening_iff.mpr ⟨x,hx,?_⟩)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2,hi.1,hi.2]
  rw [block,block,sub_add_cancel]
  exact ⟨(Icc_subset_Icc le_rfl (step hh i)).trans c,
    (Icc_subset_Icc (by linarith) le_rfl).trans c⟩

theorem cover {U S : Set ℝ} (hs : IsCompact S) (op : IsOpen U) (su : S ⊆ U) :
    ∃ (h : ℝ) (F : Finset ℤ) (G : Set ℝ), 0 < h ∧ IsOpen G ∧ S ⊆ G ∧
      G ⊆ ⋃ i ∈ F, block h i ∧ ∀ i ∈ F, block h i ⊆ U := by
  obtain ⟨d,hd,sub⟩ := hs.exists_thickening_subset_open op su
  let h := d/3
  have hh : 0 < h := by unfold h; positivity
  have e : thickening (3*h) S ⊆ U := by rwa [show 3*h = d by unfold h;ring]
  let J := {i : ℤ // block h (i-1) ⊆ U ∧ block h i ⊆ U}
  let A (i : J) := band h i.val
  have opA (i : J) : IsOpen (A i) := isOpen_Ioo
  have all : S ⊆ ⋃ i : J, A i := by
    intro x hx
    obtain ⟨i,hi⟩ := choose hh x
    exact mem_iUnion.mpr ⟨⟨i,small hh e hx hi⟩,hi⟩
  obtain ⟨I,cvr⟩ := hs.elim_finite_subcover A opA all
  let F := I.biUnion fun i => ({i.val-1,i.val} : Finset ℤ)
  refine ⟨h,F,⋃ i ∈ I, A i,hh,isOpen_iUnion (fun i => isOpen_iUnion (fun _ => opA i)),cvr,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨hi',hx'⟩ := mem_iUnion.mp hi
    rcases le_total x (node h i.val) with b|b
    · refine mem_iUnion.mpr ⟨i.val-1,mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr
        ⟨i,hi',by simp⟩,?_⟩⟩
      rw [block,sub_add_cancel]
      exact ⟨hx'.1.le,b⟩
    exact mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr
      ⟨i,hi',by simp⟩,b,hx'.2.le⟩⟩
  intro j hj
  obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact i.property.1
  exact i.property.2

theorem cost {U : Set ℝ} {h : ℝ} (hh : 0 < h) {F : Finset ℤ}
    (sub : ∀ i ∈ F, block h i ⊆ U) (fin : volume U ≠ ∞) :
    (∑ i ∈ F, (node h (i+1) - node h i)) ≤ volume.real U := by
  let A (i : ℤ) := Ioc (node h i) (node h (i+1))
  have m : Monotone (node h) := fun _ _ e =>
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr e) hh.le
  have d : PairwiseDisjoint (↑F : Set ℤ) A := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases ne.lt_or_gt with a|a
    · exact hy.1.not_ge (hx.2.trans (m a))
    exact hx.1.not_ge (hy.2.trans (m a))
  have incl : (⋃ i ∈ F, A i) ⊆ U :=
    iUnion₂_subset fun i hi => Ioc_subset_Icc_self.trans (sub i hi)
  have a := measureReal_mono incl fin
  rw [measureReal_biUnion_finset d (fun _ _ => measurableSet_Ioc)
    (fun _ _ => measure_Ioc_lt_top.ne)] at a
  exact le_trans (Finset.sum_le_sum fun i _ =>
    (Real.volume_real_Ioc_of_le (step hh i)).symm.le) a

end SliceOscillations.Averages.Mesh
