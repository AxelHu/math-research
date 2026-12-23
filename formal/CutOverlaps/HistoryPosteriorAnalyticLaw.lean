import CutOverlaps.HistoryPosteriorAnalyticScale
import CutOverlaps.HistoryPosteriorLevels

/-! A genuine law on the inserted words. The constant in the
exponential collision estimate is fixed by the analytic comparison. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open DistinctPressure.PacketGain.Guarding CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior.Analytic
open Components Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {n m d l k u t M : ℕ}
    {r : Atlas G} (z : r.Reserve)

abbrev Fill (d l : ℕ) := Row (Word z.S.A l) d

def weights (d l : ℕ) := wordLaw (Line.Iid.weight z.S.ν (n := l)) d

theorem weight_nn (w : Fill z d l) : 0 ≤ weights z d l w :=
  (flat_pos w).le.trans_eq (z.mass w).symm

theorem weight_total (d l : ℕ) : ∑ w, weights z d l w = 1 := by
  have h : (Fintype.card (Fill z d l):ℝ) ≠ 0 := by positivity
  simp only [weights,z.mass,flat,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ h

def gamma := -Pressure.bits z.factor / 2

theorem gamma_pos : 0 < gamma z := by
  have pos : 0 < z.factor := Real.exp_pos _
  have low := (Pressure.bits_le_iff zero_lt_one pos).not.mpr z.decay.not_ge
  rw [Pressure.bits_one] at low
  exact half_pos (neg_pos.mpr (lt_of_not_ge low))

theorem gain (long : 1 ≤ gamma z * l) :
    2*z.factor^l ≤ tolerance (gamma z*l) := by
  have pos : 0 < z.factor := Real.exp_pos _
  apply (Pressure.bits_le_iff (mul_pos (by norm_num) (pow_pos pos l)) (tolerance_pos _)).mp
  rw [Pressure.bits_mul (by norm_num) (pow_pos pos l),Pressure.bits_pow,Pressure.bits_two,
    tolerance,Pressure.bits_two_rpow]
  unfold gamma at *
  linarith only [long]

theorem length_bound {S : SlotLaw G} (h : Pattern S d l)
    (a : Fin d → Piece G) (w : Row (Word S.A l) d)
    (positive : ∀ i, 0 < (a i).length) :
    d ≤ (h.product a w).length := by
  have le (f : Fin d → Piece G) (all : ∀ i, 0 < (f i).length) (j : ℕ) (hj : j ≤ d) :
      j ≤ (Guarding.start f j).length := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      let i : Fin d := ⟨j,hj⟩
      rw [show j+1=i.val+1 from rfl,start_next]
      exact Nat.add_le_add (ih (Nat.le_of_succ_le hj)) (all i)
  have live (i) : 0 < (h.step a w i).length :=
    Nat.add_pos_right _ (Nat.add_pos_left (positive i) _)
  simpa only [Guarding.start,List.take_of_length_le (by simp :
    (List.ofFn (h.step a w)).length ≤ d),Pattern.product] using le _ live d le_rfl

end CutOverlaps.History.Posterior.Analytic
