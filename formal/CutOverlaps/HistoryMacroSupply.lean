import CutOverlaps.HistoryMacroScore
import CutOverlaps.HistoryMacroBudget

/-! The random scale change uses at most 10M N/b independent complete
packets. The derivative cost is at most 20M N. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

namespace Cut
variable {r : Original G q} {L : Bool → Piece G} {T : Fin J → Piece G}
    (s : Cut r L T) (p : ℕ)

variable [NeZero J] {η : ℝ} {F : ℕ}

set_option maxHeartbeats 500000 in
include s in
theorem supply (active : 0 < M) (pos : 0 ≤ δ) (err : 0 ≤ ε)
    (h : Profile.Good D J δ n c c q.ν r.piece)
    (hn : 0 < n) (small : c ≤ n) (rate : 12*c*δ ≤ ε*n)
    (long : 1 ≤ F) (wide : 4*δ ≤ ε*F)
    (precise : ∀ N ≥ n, Gate.Precise D M N)
    (gain : ∀ N ≥ n, Gate.Gain L T M N δ ε η) :
    Supply r n F (10*M) (20*M) η := by
  intro N hN
  have big : n ≤ N := (Nat.le_mul_of_pos_left n long).trans hN
  let p := depth n N
  have live : 0 < p := Nat.succ_pos _
  have high : 2*N ≤ p*n := deep hn N
  have first (w : Word q.A p) : ((2*N:ℕ):ℝ) ≤ (r.row w).cost :=
    (Nat.cast_le.mpr high).trans ((row_good r pos h p live).low w)
  have start : 4*n*δ ≤ ε*N := by
    have g : (F:ℝ)*n ≤ N := by exact_mod_cast hN
    linarith only [mul_le_mul_of_nonneg_right wide (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left g err]
  refine ⟨M*width p,length_budget hn big M,s.visible p M,?_,s.near p active first,
    s.score p (precise N big) (gain N big) first ?_⟩
  · intro w
    have len : 0 < M*width p := Nat.mul_pos active (by unfold width; omega)
    have top := (row_good r pos h _ len).high w
    refine ((cost_le_charge D _).trans top).trans ?_
    rw [Nat.cast_mul (M*width p) n,Nat.cast_mul (M*width p) c,←mul_add]
    exact price_budget big small M
  intro y
  exact (s.inner_profile pos h p live (by omega : N ≤ p*n) y).trans
    (profile_budget pos err big small rate start J)

end Cut
end CutOverlaps.History.Macro
