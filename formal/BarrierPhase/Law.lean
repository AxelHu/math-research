import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Finite averages and the centered displacement law

The index can enumerate every child of every possible family.
The weights of this law already include the tilt by exp(-X).
-/

namespace BarrierPhase

open Real

noncomputable section

variable {Ω : Type*} [Fintype Ω]

structure Prob (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1

namespace Prob

variable (P : Prob Ω)

def avg (f : Ω → ℝ) := ∑ i, P.p i * f i

@[simp] theorem const (a : ℝ) : P.avg (fun _ ↦ a) = a := by
  rw [avg, ← Finset.sum_mul, P.mass, one_mul]

theorem add (f g : Ω → ℝ) :
    P.avg (fun i ↦ f i + g i) = P.avg f + P.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem sub (f g : Ω → ℝ) :
    P.avg (fun i ↦ f i - g i) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem mul (a : ℝ) (f : Ω → ℝ) :
    P.avg (fun i ↦ a * f i) = a * P.avg f := by
  rw [avg,avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : P.avg f ≤ P.avg g :=
  Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (P.nonneg i))

theorem le_const {f : Ω → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : P.avg f ≤ c :=
  (P.mono (g := fun _ ↦ c) h).trans_eq (P.const _)

theorem const_le {f : Ω → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) : c ≤ P.avg f :=
  (P.const _).symm.trans_le (P.mono (f := fun _ ↦ c) h)

theorem abs_le {f : Ω → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) : |P.avg f| ≤ c := by
  rw [_root_.abs_le]
  exact ⟨P.const_le fun i ↦ (_root_.abs_le.mp (h i)).1,
         P.le_const fun i ↦ (_root_.abs_le.mp (h i)).2⟩

theorem term_le {f : Ω → ℝ} (hf : ∀ i, 0 ≤ f i) (x : Ω) :
    P.p x * f x ≤ P.avg f :=
  Finset.single_le_sum (fun i _ ↦ mul_nonneg (P.nonneg i) (hf i)) (Finset.mem_univ x)

end Prob

structure Step (Ω : Type*) [Fintype Ω] where
  Q : Prob Ω
  X : Ω → ℝ
  center : Q.avg X = 0
  variance : 0 < Q.avg (fun i ↦ X i^2)

namespace Step

variable (D : Step Ω)

def C := π^2 / 2 * D.Q.avg (fun i ↦ D.X i^2)

theorem C_pos : 0 < D.C := mul_pos (by positivity) D.variance

theorem negative : ∃ i, 0 < D.Q.p i ∧ D.X i < 0 := by
  by_contra! h
  have hn (i : Ω) : 0 ≤ D.Q.p i * D.X i := by
    rcases (D.Q.nonneg i).eq_or_lt with hp | hp
    · rw [← hp,zero_mul]
    · exact mul_nonneg hp.le (h i hp)
  have hz (i : Ω) : D.Q.p i * D.X i = 0 := by
    refine le_antisymm ?_ (hn i)
    exact (Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)).trans_eq D.center
  apply D.variance.ne
  symm
  apply Finset.sum_eq_zero
  intro i _
  dsimp only
  rw [sq, ← mul_assoc, hz, zero_mul]

theorem exp_gap : 1 < D.Q.avg (fun i ↦ exp (-(D.X i)/2)) := by
  obtain ⟨x,hx,hn⟩ := D.negative
  have h : D.Q.avg (fun i ↦ (-1/2) * D.X i + 1) <
      D.Q.avg (fun i ↦ exp (-(D.X i)/2)) := by
    apply Finset.sum_lt_sum
    · intro i _
      apply mul_le_mul_of_nonneg_left _ (D.Q.nonneg i)
      dsimp only
      rw [show (-1/2:ℝ) * D.X i = -(D.X i)/2 by ring]
      exact add_one_le_exp _
    · refine ⟨x,Finset.mem_univ x,mul_lt_mul_of_pos_left ?_ hx⟩
      dsimp only
      rw [show (-1/2:ℝ) * D.X x = -(D.X x)/2 by ring]
      exact add_one_lt_exp (by linarith)
  rw [D.Q.add, D.Q.mul, D.center,D.Q.const, mul_zero, zero_add] at h
  exact h

theorem bounded : ∃ B : ℝ, 1 ≤ B ∧ ∀ i, |D.X i|+1 ≤ B := by
  refine ⟨(∑ i, |D.X i|)+1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro i
  gcongr
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (D.X j)) (Finset.mem_univ i)

end Step

end

end BarrierPhase
