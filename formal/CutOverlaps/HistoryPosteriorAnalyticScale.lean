import CutOverlaps.HistoryGuardCubic
import CutOverlaps.PacketGainSplitWitness

/-! One linear coarse scale and one quadratic terminal budget in the
total original length, with constants fixed before any template. -/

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

def budget (C D J R M : ℕ) :=
  max (1+C*(D+J)) (D+1 + C*(D+1)*(R*(C*(D+1)*(D+M+1))))

def size (M : ℕ) := budget z.fees.C z.fees.D z.fees.J z.M M

theorem start_budget {C D J R : ℕ} (hm : 1 ≤ m) (hd : d ≤ m)
    (le : budget C D J R M*m ≤ t) :
    d+C*(D*m+J) ≤ t :=
  (CutOverlaps.History.Trial.GuardPower.early hm hd).trans
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans le)

theorem terminal_budget (C D R M m n u : ℕ) (hm : m ≤ u) :
    D*m+(C*(D*m+1)*(R*(C*(D*m+1)*(D*m+(u+M*n+1))))+1) ≤
      (D+1+C*(D+1)*(R*(C*(D+1)*(D+M+1))))*(m+1)^2*(u+n+1) := by
  have small : D*m+1 ≤ (D+1)*(m+1) := by rw [Nat.add_mul,Nat.mul_add]; omega
  have linear : D*m+(u+M*n+1) ≤ (D+M+1)*(u+n+1) := by
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    have first := Nat.mul_le_mul_left D (show m ≤ u+n+1 by omega)
    have second := Nat.mul_le_mul_left M (show n ≤ u+n+1 by omega)
    omega
  have base : (m+1) ≤ (m+1)^2*(u+n+1) :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans (by
      rw [sq]
      exact Nat.le_mul_of_pos_right _ (by omega))
  rw [←add_assoc,add_right_comm]
  calc
    _ ≤ (D+1)*((m+1)^2*(u+n+1)) +
        C*((D+1)*(m+1))*(R*(C*((D+1)*(m+1))*((D+M+1)*(u+n+1)))) := by
      exact Nat.add_le_add (small.trans (Nat.mul_le_mul_left _ base))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ small)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ small) linear)))
    _ = _ := by ring

theorem finish_budget (start : size z M*m ≤ t) (late : t ≤ u) (n : ℕ) :
    z.fees.terminal m (z.M*(z.fees.amplify m (z.fees.D*m+(u+M*n+1)))) ≤
      size z M*(m+1)^2*(u+n+1) := by
  have one : 1 ≤ size z M :=
    (Nat.le_add_right _ _).trans (le_max_left _ _)
  have hm := (Nat.le_mul_of_pos_left m one).trans (start.trans late)
  exact (terminal_budget z.fees.C z.fees.D z.M M m n u hm).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))

theorem room (start : size z M*m ≤ t) (hm : 1 ≤ m) (hd : d ≤ m) :
    d*period t ≤ period (z.fees.need m) := by
  apply CutOverlaps.History.Trial.GuardPower.coarse
  exact_mod_cast start_budget hm hd start

end CutOverlaps.History.Posterior.Analytic
