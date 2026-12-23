import CutOverlaps.HistoryCylinderStamp

/-! All normalized inputs have bounded coordinate and linearly
bounded logarithmic secant. This bound uses only the segment
length, independently of the number of packets. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
open DistinctPressure Pressure Pressure.Interval PacketGain
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {x y : ℝ} {U V : Piece G}

variable {L : ℝ} {C : MarkerChart seg} {m B : ℕ}

def limit (G : Generators σ) (L : ℝ) (B : ℕ) :=
  2*L + (B:ℝ) * |Real.log G.lo|

theorem logged (ch : Chart C L) (hm : 1 ≤ m) (len : U.length ≤ B*m) :
    Limited (C.C ∘ line U) (limit G L B) m := by
  let v := C.C ∘ line U
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have l1 := ch.big
  have pl : 0 < L := zero_lt_one.trans_le l1
  have bounded : Input v L := fun _ ht => ch.val _ (line_maps U ht)
  have low : G.lo^U.length ≤ L*|gap v| :=
    (gap_lower U).trans (ch.lower (line_maps U zero) (line_maps U one))
  have pos : 0 < |gap v| :=
    pos_of_mul_pos_right ((pow_pos G.lo_pos _).trans_le low) pl.le
  have price := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 2*L by positivity)
  have load : 2*L ≤ limit G L B * m := by
    unfold limit
    rw [add_mul]
    exact (by simpa only [mul_one] using price : 2*L ≤ 2*L*m).trans
      (le_add_of_nonneg_right (by positivity))
  refine ⟨pos,(bounded 0 zero).trans ((by linarith only [pl] : L ≤ 2*L).trans load),
    abs_le.mpr ⟨?_,?_⟩⟩
  · have slope := Real.log_le_log (pow_pos G.lo_pos _) low
    rw [Real.log_pow,Real.log_mul pl.ne' pos.ne'] at slope
    have size : (U.length:ℝ) ≤ B*(m:ℝ) := by exact_mod_cast len
    have bound := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log G.lo)) (Nat.cast_nonneg U.length)
    have tr := mul_le_mul_of_nonneg_right size (abs_nonneg (Real.log G.lo))
    change -(limit G L B * m) ≤ Real.log |gap v|
    unfold limit
    linarith only [price,tr,bound,slope,Real.log_le_sub_one_of_pos pl,pl]
  exact ((Real.log_le_sub_one_of_pos pos).trans (sub_le_self _ zero_le_one)).trans
    (bounded.span.trans load)

end CutOverlaps.History.Cylinder
