import CutOverlaps.FiniteSchedule

/-! The deterministic delay and the fixed and moving histories
needed for the fine conditional information comparison. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells Components Phase

theorem sqrt_short : Short (fun n => Nat.sqrt n + 1) := by
  apply Short.plus (m := Nat.sqrt) (N := 1)
  intro ε pos
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/ε^2))
  filter_upwards [big] with n high
  have le : (Nat.sqrt n:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have h := (div_le_iff₀ (by positivity : 0 < ε^2)).mp high
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [le,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

theorem sqrt_delay {n i : ℕ} (late : Nat.sqrt n + 1 ≤ i) : n ≤ i^2 :=
  (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left late _)

variable {A X K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)
    (Z : ℕ → Cells X)

def reading (i : ℕ) :=
  (Grid.past A i).pair ((s.observed meas).read (schedule f Z i))

theorem reading_inc (i j : ℕ) (le : i ≤ j) :
    (reading s meas Z j).refines (reading s meas Z i) := by
  intro x y h
  exact ⟨Grid.past_refines le x h.1,later_schedule f Z i j le (s.point x) h.2⟩

theorem moved_reading (i : ℕ) :
    Grid.moved (reading s meas Z i) i =
      (words A i).pair (((s.observed meas).moved i).read (schedule f Z i)) := by
  apply Cells.ext
  intro x
  change (Grid.moved (Grid.past A i) i).atPoint x ∩
    (((s.observed meas).moved i).read (schedule f Z i)).atPoint x = _
  rw [Chunk.at_start]
  rfl

theorem reading_grows (i : ℕ) :
    (Grid.moved (reading s meas Z (i+1)) (i+1)).refines
      ((Grid.moved (reading s meas Z i) i).pair (nextLetter A i)) := by
  rw [moved_reading,moved_reading,Chunk.join_words]
  intro x y hy
  refine ⟨⟨hy.1.1,?_⟩,hy.1.2⟩
  have step (x : Path A) : (f (x i)).map (s.point (shift ((i+1:ℕ):ℤ) x)) =
      s.point (shift i x) := by
    have eq := s.step (shift i x)
    rw [show shift i x 0 = x i by simp [shift],
      show shift 1 (shift i x) = shift ((i+1:ℕ):ℤ) x by
        funext j; simp [shift,add_comm,add_left_comm]] at eq
    exact eq
  have label : block 0 1 (shift i y) = block 0 1 (shift i x) := hy.1.2
  have same : y i = x i := by simpa [block,shift] using congrFun label 0
  change s.point (shift i y) ∈ (schedule f Z i).atPoint (s.point (shift i x))
  rw [←step y,←step x,same]
  exact after_letter f Z i (x i) _ _ hy.2

end CutOverlaps.Information
