import CutOverlaps.HistorySimDichotomy
import CutOverlaps.HistorySimCodes

/-! Read the dimension in the original affine domain, keeping
the equality of products and their rate explicit. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
namespace Frame
variable {A : Type*} (q : Frame A)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {U : Set ℂ}

theorem from_exact (family : RealMultipliers.OpenFamily U q.map) (p : Process A)
    {D d : ℝ} (dim : Ball.Exact (q.image p) D) (nn : 0 ≤ D)
    (value : D = min d (rateOf q.letter p / Natural.chi p q.marker)) :
    SourceConclusion U q.map p d := by
  intro o ho
  obtain ⟨u⟩ := Curve.coding family ho
  rw [q.time]
  refine ⟨u.limit,u.meas,fun w => u.sub (u.point w),q.chi_pos p,rateOf q.letter p,?_,?_⟩
  · apply (rate_limit q.letter p).congr'
    filter_upwards with n
    rw [q.labels family.op family.conn.nonempty]
  rw [←value]
  refine Curve.transport (Natural.measurable q.clock q.bounded) u.meas zero_lt_one
    ?_ ?_ nn dim
  · intro x y
    rw [q.read _ ho u,q.read _ ho u,embed.isometry.dist_eq,one_mul]
  intro x y
  rw [q.read _ ho u,q.read _ ho u,embed.isometry.dist_eq,one_mul]

theorem source (family : RealMultipliers.OpenFamily U q.map) (p : Process A)
    {D : ℝ} (dim : Ball.Exact (q.image p) D) (nn : 0 ≤ D)
    (le : D * Natural.chi p q.marker ≤ rateOf q.letter p) :
    SourceConclusion U q.map p D :=
  q.from_exact family p dim nn (min_eq_left ((le_div_iff₀ (q.chi_pos p)).mpr le)).symm

end Frame
end CutOverlaps.History.Sim
