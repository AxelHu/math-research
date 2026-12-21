import CutOverlaps.ProjectionRate
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Every coordinate of the coding is a measurable function
of the actual point. A bounded Lipschitz extension works on
the whole domain even if only a thin set is visited. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Cells Components Observation

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X]
    {f : A → Action X} (s : Presentation f K)

theorem coordinate (i : K) :
    ∃ d : X → ℝ, Continuous d ∧ (∀ z, |d z| ≤ |s.coding.bound|) ∧
      ∀ x, d (s.point x) = s.coding.value x i := by
  classical
  let a (z : X) := if h : z ∈ range s.point then s.coding.value (Classical.choose h) i else 0
  have eq (x) : a (s.point x) = s.coding.value x i := by
    have hx : s.point x ∈ range s.point := mem_range_self _
    have v := s.upper (Classical.choose hx) x i
    rw [Classical.choose_spec hx,dist_self] at v
    rw [show a (s.point x) = _ from dif_pos hx]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp v)
  have lip : LipschitzOnWith 1 a (range s.point) := by
    apply LipschitzOnWith.mk_one
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [eq,eq,Real.dist_eq]
    exact s.upper x y i
  obtain ⟨g,hg,ag⟩ := lip.extend_real
  let B := |s.coding.bound|
  have pos : 0 ≤ B := abs_nonneg _
  refine ⟨fun z => max (-B) (min B (g z)),
    continuous_const.max (continuous_const.min hg.continuous),?_,?_⟩
  · intro z
    exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self pos) (min_le_left _ _)⟩
  intro x
  have h := abs_le.mp ((s.coding.bounded x i).trans (le_abs_self _))
  dsimp only [B]
  rw [←ag (mem_range_self x),eq,min_eq_right h.2,max_eq_right h.1]

variable [Fintype K] [MeasurableSpace X] [BorelSpace X]

theorem grid_reading (meas : Measurable s.point) (θ : ℝ) (k : ℕ) :
    ∃ R : Cells X, (s.observed meas).read R = s.coding.cell θ k := by
  choose d cont high eq using s.coordinate
  let B := |s.coding.bound|
  let g (z : X) := fun i => digit k θ (d i z)
  have mg : Measurable g := by
    refine measurable_pi_lambda _ fun i => ?_
    exact (((cont i).measurable.add_const θ).div_const (period k)).floor
  have finite : (range g).Finite := by
    let R := Icc (digit k θ (-B)) (digit k θ B)
    have small : {u : K → ℤ | ∀ i, u i ∈ R}.Finite :=
      Set.Finite.pi' (t := fun _ : K => R) (fun _ => finite_Icc _ _)
    apply small.subset
    rintro _ ⟨z,rfl⟩
    intro i
    obtain ⟨l,u⟩ := abs_le.mp (high i z)
    exact ⟨digit_mono _ _ l,digit_mono _ _ u⟩
  refine ⟨Cells.byLabel g (fun z => mg (measurableSet_singleton z)) finite,?_⟩
  have formula (x : Path A) : g (s.point x) = s.coding.label θ k x := by
    funext i
    dsimp only [g]
    rw [eq]
    rfl
  apply Cells.ext
  intro x
  ext y
  change g (s.point y) = g (s.point x) ↔ s.coding.label θ k y = s.coding.label θ k x
  rw [formula,formula]

end CutOverlaps.Phase.Presentation
