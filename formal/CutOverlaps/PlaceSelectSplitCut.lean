import CutOverlaps.PlaceSelectSplitWindow

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

theorem Tape.cut (h : Tape d n a k c T) (P : List A) {g : List A → ℝ}
    (enough : l ≤ k)
    (pay : ∀ (U : List A) (e : ℝ) (Q : Test A),
      loss φ I P+l*n ≤ loss φ I U → fee d U + e ≤ fee d P + l*n+c →
      Tape d n a (k-l) e Q → Q (fun V => g (U ++ V)) ≤ b) :
    T (fun V => g (P ++ V)) ≤ b := by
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
    simp only [←List.append_assoc]
    refine ih i (P ++ (L.word i)) (by omega : l-s ≤ k) ?_
    intro U f Q low fee ok
    rw [Nat.cast_sub le] at low fee
    refine pay U f Q ?_ ?_ ?_
    · linarith only [low,cost_lower d P (L.word i),L.deep i]
    · linarith only [fee,fee_join d P (L.word i),L.width i]
    rwa [show s+k-l = k-(l-s) by omega]

theorem stationary.append {μ : Measure K} (h : stationary d.base.core μ T)
    (r : stationary d.base.core μ R) : stationary d.base.core μ (join T R) := by
  intro S mS
  rw [h S mS]
  refine congrArg T (funext fun U => ?_)
  simp only [act_append,preimage_comp]
  exact r (act d.base.core U ⁻¹' S) ((act_continuous d.base.core U).measurable mS)

theorem Tape.mono (h : Tape d n a k c T) {f g : List A → ℝ}
    (le : ∀ U, f U ≤ g U) : T f ≤ T g := by
  induction h generalizing f g with
  | nil => exact le _
  | put S _ ih =>
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ih i (fun _ => le _)) (S.nn i)

theorem Tape.sum (h : Tape d n a k c T) {B : Type*} (J : Finset B)
    (f : B → List A → ℝ) : T (fun U => ∑ i ∈ J, f i U) = ∑ i ∈ J, T (f i) := by
  induction h generalizing f with
  | nil => rfl
  | put S _ ih =>
    rw [Slot.follow]
    simp only [Slot.follow]
    rw [Finset.sum_comm (s := J)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih i (fun j V => f j ((S.word i) ++ V)),Finset.mul_sum]

theorem Tape.iterate {μ : Measure K} (h : Tape d n a k c T)
    (fixed : stationary d.base.core μ T) (j : ℕ) :
    ∃ Q, Tape d n a (j*k) (j*c) Q ∧ stationary d.base.core μ Q := by
  induction j with
  | zero =>
    rw [Nat.zero_mul,Nat.cast_zero,zero_mul]
    exact ⟨pure [],.nil le_rfl,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨R,hr,fix⟩ := ih
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ⟨join R T,hr.concat h,fix.append (d := d) fixed⟩

end Split

end CutOverlaps.History.Sets
