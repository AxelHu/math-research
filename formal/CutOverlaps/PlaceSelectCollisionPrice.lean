import CutOverlaps.PlaceSelectCollisionTarget

/-! Uniform slots and transfer of the quantitative budget. The size
of one slot is fixed before choosing the number of rows or targets. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l t u M : ℕ}
omit [Fintype A] [Nonempty A]

open AnalyticOverlaps.Guard
open CutOverlaps.History.Posterior.Analytic (start_budget terminal_budget)

variable {r : Context φ I} (z : r.Reserve)

def size (M : ℕ) := CutOverlaps.History.Posterior.Analytic.budget z.fees.C z.fees.D z.fees.J z.M M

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

abbrev Fill (d l : ℕ) := Row (Word z.S.A l) d

def weights (d l : ℕ) := wordLaw (Line.Iid.weight z.S.ν (n := l)) d

theorem weight_nn (w : Fill z d l) : 0 ≤ weights z d l w :=
  (flat_pos w).le.trans_eq (z.mass w).symm

theorem weight_total (d l : ℕ) : ∑ w, weights z d l w = 1 := by
  have h : (Fintype.card (Fill z d l):ℝ) ≠ 0 := by positivity
  simp only [weights,z.mass,flat,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ h

theorem length_bound {S : Deck A} (h : Pattern S d l)
    (a : Fin d → List A) (w : Row (Word S.A l) d)
    (positive : ∀ i, 0 < (a i).length) :
    d ≤ (h.product a w).length := by
  have le (f : Fin d → List A) (all : ∀ i, 0 < (f i).length) (j : ℕ) (hj : j ≤ d) :
      j ≤ (Shield.start f j).length := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      let i : Fin d := ⟨j,hj⟩
      rw [show j+1=i.val+1 from rfl,start_next,List.length_append]
      exact Nat.add_le_add (ih (Nat.le_of_succ_le hj)) (all i)
  have live (i) : 0 < (h.step a w i).length := by
    rw [Pattern.step,List.length_append,List.length_append]
    exact Nat.add_pos_right _ (Nat.add_pos_left (positive i) _)
  simpa only [Shield.start,List.take_of_length_le (by simp :
    (List.ofFn (h.step a w)).length ≤ d),Pattern.product] using le _ live d le_rfl


end CutOverlaps.History.Sets.Shield
