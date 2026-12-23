import CutOverlaps.HistoryTailPower

/-! Reveal the prefix through a prescribed number of separated
stages. The skipped part and the residual continuation share the
same overhead, with no factor depending on the depth. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {s : ℕ} {T R : Test G}

theorem Tape.cut (h : Tape D n a k c T) (P : Piece G) {g : Piece G → ℝ}
    (enough : l ≤ k)
    (pay : ∀ (U : Piece G) (e : ℝ) (Q : Test G),
      P.cost+l*n ≤ U.cost → charge D U + e ≤ charge D P + l*n+c →
      Tape D n a (k-l) e Q → Q (fun V => g (U.join V)) ≤ b) :
    T (fun V => g (P.join V)) ≤ b := by
  induction h generalizing P l with
  | nil nn =>
    obtain rfl := Nat.eq_zero_of_le_zero enough
    exact pay P _ _ (by simp) (by simp) (.nil nn)
  | @put s k c e L tail rest ih =>
    by_cases zero : l = 0
    · subst l
      exact pay P _ _ (by simp) (by simp) (.put L rest)
    have le : s ≤ l := L.single.trans (Nat.one_le_iff_ne_zero.mpr zero)
    refine L.average (fun i => ?_)
    simp only [←Piece.join_assoc]
    refine ih i (P.join (L.piece i)) (by omega : l-s ≤ k) ?_
    intro U f Q low fee ok
    rw [Nat.cast_sub le] at low fee
    refine pay U f Q ?_ ?_ ?_
    · linarith only [low,Piece.cost_lower P (L.piece i),L.deep i]
    · linarith only [fee,charge_join D P (L.piece i),L.width i]
    rwa [show s+k-l = k-(l-s) by omega]

theorem stationary.append {μ : Measure unitInterval} (h : stationary μ T)
    (r : stationary μ R) : stationary μ (join T R) := by
  intro S mS
  rw [h S mS]
  refine congrArg T (funext fun U => ?_)
  exact r (U.act ⁻¹' S) ((act_continuous U).measurable mS)

theorem Tape.mono (h : Tape D n a k c T) {f g : Piece G → ℝ}
    (le : ∀ U, f U ≤ g U) : T f ≤ T g := by
  induction h generalizing f g with
  | nil => exact le _
  | put S _ ih =>
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ih i (fun _ => le _)) (S.nn i)

theorem Tape.sum (h : Tape D n a k c T) {A : Type*} (J : Finset A)
    (f : A → Piece G → ℝ) : T (fun U => ∑ i ∈ J, f i U) = ∑ i ∈ J, T (f i) := by
  induction h generalizing f with
  | nil => rfl
  | put S _ ih =>
    rw [Slot.follow]
    simp only [Slot.follow]
    rw [Finset.sum_comm (s := J)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih i (fun j V => f j ((S.piece i).join V)),Finset.mul_sum]

theorem Tape.iterate {μ : Measure unitInterval} (h : Tape D n a k c T)
    (fixed : stationary μ T) (j : ℕ) :
    ∃ Q, Tape D n a (j*k) (j*c) Q ∧ stationary μ Q := by
  induction j with
  | zero =>
    rw [Nat.zero_mul,Nat.cast_zero,zero_mul]
    exact ⟨pure (Piece.empty G),.nil le_rfl,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨R,hr,fix⟩ := ih
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ⟨join R T,hr.concat h,fix.append fixed⟩

end CutOverlaps.History.Tail
