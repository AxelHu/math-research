import CutOverlaps.PastCells

/-! Fine readings of an infinite coded point. The partition is a
finite measurable one, with no assumption of null grid boundaries.
Passing to a finite word costs a dimension-dependent number of bits. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Packet

variable {K Ω : Type*} [Fintype K] [MeasurableSpace Ω]
    (X : Ω → Space K) (k : ℕ)

theorem mesh_measurable (mx : Measurable X) :
    Measurable (fun x => (Natural.grid K).cell k (X x)) := by
  refine measurable_pi_lambda _ fun i => ?_
  simp only [Natural.label]
  exact (measurable_const.mul ((by fun_prop :
    Measurable (fun z : Space K => z i)).comp mx)).floor

omit [MeasurableSpace Ω] in
theorem mesh_finite (bound : ∀ x, ‖X x‖ ≤ 2) :
    (Set.range (fun x => (Natural.grid K).cell k (X x))).Finite := by
  let B := (2:ℝ)^k*2
  refine (Fintype.piFinset (fun _ : K => Finset.Icc ⌊-B⌋ ⌊B⌋)).finite_toSet.subset ?_
  rintro _ ⟨x,rfl⟩
  have h (i) : |(2:ℝ)^k * X x i| ≤ B := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
    have lo : |X x i| ≤ ‖X x‖ := PiLp.norm_apply_le (X x) i
    exact mul_le_mul_of_nonneg_left (lo.trans (bound _)) (by positivity)
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  refine ⟨?_,?_⟩
  · simp only [Natural.label]
    exact Int.floor_mono (abs_le.mp (h i)).1
  simp only [Natural.label]
  exact Int.floor_mono (abs_le.mp (h i)).2

def reading (mx : Measurable X) (bounded : ∀ x, ‖X x‖ ≤ 2) :=
  byLabel (fun x => (Natural.grid K).cell k (X x))
    (fun z => (mesh_measurable X k mx) (measurableSet_singleton z)) (mesh_finite X k bounded)

def truncation (K : Type*) [Fintype K] := |Natural.fee K ⌈extent K + 4⌉₊|

theorem read_near (mx : Measurable X) (bounded : ∀ x, ‖X x‖ ≤ 2)
    (Y : Ω → Space K) (B : Cells Ω)
    (exactRead : ∀ x y, y ∈ B.atPoint x →
      (Natural.grid K).cell k (Y y) = (Natural.grid K).cell k (Y x))
    (close : ∀ x, (2:ℝ)^k * dist (X x) (Y x) ≤ 2)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    entropy μ Set.univ (reading X k mx bounded) (blank _) ≤
      entropy μ Set.univ B (blank _) + truncation K := by
  let V := reading X k mx bounded
  have e := Shared.signal μ V (blank _) B
  rw [pair_unit] at e
  have b : entropy μ Set.univ V B ≤ Natural.fee K ⌈extent K+4⌉₊ := by
    apply Natural.bounded_read μ (fun _ => k) X ⌈extent K+4⌉₊
    · intro x z
      simp only [Prod.mk.injEq,true_and]
      rfl
    · exact fun _ _ _ => rfl
    intro x z hz
    have g : (2:ℝ)^k * dist (Y x) (Y z) ≤ extent K :=
      (Natural.grid K).small _ _ _ (exactRead x z hz).symm
    have a := mul_le_mul_of_nonneg_left (dist_triangle4 (X x) (Y x) (Y z) (X z))
      (by positivity : 0 ≤ (2:ℝ)^k)
    rw [dist_comm (Y z) (X z)] at a
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [a,g,close x,close z]
  exact e.trans (by rw [add_comm]; exact add_le_add le_rfl (b.trans (le_abs_self _)))

end CutOverlaps.Dictionary.Past
