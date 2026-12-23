import CutOverlaps.ClockPacketSlopes
import CutOverlaps.HistoryTailScale

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Pressure Pressure.Interval History.Cylinder
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    (D : Distortion.Data G.map Line.segment)

/-- One distortion overhead for the entire product, including the
fixed row and every independent clock packet. -/
def Smooth (C : ℝ) := 1 ≤ C ∧ ∀ U : Piece G, ∃ V : ℝ → ℝ,
  Scale C (tolerance (History.Tail.charge D U)) (line U) V

theorem smooth (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) Line.segment) :
    ∃ C, Smooth D C := by
  obtain ⟨L,large,bound⟩ := History.Jet.normalized G hol 2
  let t := tolerance (History.Tail.toll D)
  have pt : 0 < t := tolerance_pos _
  have ht : t ≤ 1 := by
    simpa [tolerance] using tolerance_anti (History.Tail.toll_nn D)
  let C := L/t
  have pc : 1 ≤ C := (one_le_div pt).mpr (ht.trans large)
  refine ⟨C,pc,?_⟩
  intro U
  obtain ⟨f,ext,an,cap⟩ := bound U.value.property
  have same : EqOn (line U) f Line.segment := agrees ext
  let a := tolerance (History.Tail.charge D U)
  have pa : 0 < a := tolerance_pos _
  have ca : C*a = L * LipEnd.scale U.value.val := by
    unfold a C t History.Tail.charge
    rw [Grid.tolerance_add,History.Tail.tol_cost,mul_comm (LipEnd.scale _),
      ←mul_assoc,div_mul_cancel₀ _ (tolerance_pos _).ne']
  have nn := mul_nonneg (zero_le_one.trans pc) pa.le
  have slope (x : ℝ) (hx : x ∈ Line.segment) : |deriv f x| ≤ C*a := by
    rw [ca]
    exact (ext.deriv_le ⟨x,hx⟩).trans (le_mul_of_one_le_left (LipEnd.scale_nonneg _) large)
  have swing (x : ℝ) (hx : x ∈ Line.segment) (y : ℝ) (hy : y ∈ Line.segment) :
      |deriv f x - deriv f y| ≤ C*a*|x-y| := by
    obtain ⟨z,hz,e⟩ := History.Jet.secant an.deriv.differentiableOn hy hx
    rw [e,abs_mul,ca]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have b := cap z hz 0 Line.origin 2 (by decide) le_rfl
    rw [iteratedDeriv_succ,iteratedDeriv_one] at b
    exact b.trans (mul_le_mul_of_nonneg_left (ext.deriv_le ⟨0,Line.origin⟩) (zero_le_one.trans large))
  refine ⟨deriv f,pa,pc,slope,?_,swing,?_⟩
  · intro x hx y hy
    rw [line_apply _ hx,line_apply _ hy,←Real.dist_eq,←Real.dist_eq]
    exact History.Tail.inverse D U ⟨x,hx⟩ ⟨y,hy⟩
  · intro x hx y hy
    rw [same hx,same hy]
    exact quadratic an swing nn hx hy

end DistinctPressure.PacketGain.Clock
