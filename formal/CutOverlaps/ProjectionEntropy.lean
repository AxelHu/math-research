import CutOverlaps.PointCoding

/-! The exact telescoping identity for projection entropy.
Conditioning on a point means taking all finite measurable
readings. Only stationarity and injectivity are used here. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Observation
open Cells Components Phase

variable {A X K : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSingletonClass A] [Fintype A]
    (Y : Observation (Path A) X) (p : Process A)

def projection := (Y.moved 1).alone p (Grid.letter A) - Y.alone p (Grid.letter A)

def increment (n : ℕ) := (Y.moved n).alone p (words A n) - Y.alone p (words A n)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem moved_zero : Y.moved 0 = Y := by
  have eq : shift (A := A) ((0:ℕ):ℤ) = id := funext Coding.shift_zero
  cases Y
  unfold moved
  congr 1
  rw [eq]
  rfl

theorem before (n : ℕ) : (words A (n+1)).refines (words A n) :=
  fun _ _ h => shorter_prefix (Nat.le_succ n) h

theorem end_letter (n : ℕ) : (words A (n+1)).refines (Grid.moved (Grid.letter A) n) := by
  intro x y h
  apply Grid.mem_letter.mpr
  change block 0 (n+1) y = block 0 (n+1) x at h
  simpa [block] using congrFun h (Fin.last n)

end CutOverlaps.Observation

namespace CutOverlaps.Phase.Presentation
open Cells Components Observation

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)
    (inj : ∀ a, Function.Injective (f a).map) (p : Process A)

include inj in
theorem increment_succ (n : ℕ) :
    (s.observed meas).increment p (n+1) =
      (s.observed meas).increment p n + (s.observed meas).projection p := by
  let Y := s.observed meas
  let last := Grid.moved (Grid.letter A) n
  have old := Y.decompose p (before n)
  have next := (Y.moved n).decompose p (before n)
  have first := (Y.moved n).decompose p (end_letter n)
  have final := (Y.moved (n+1)).decompose p (end_letter n)
  have one := s.first_word meas inj p (words A (n+1)) n
  have two := s.last_letter meas inj p (words A (n+1)) n
  have a : (Y.moved n).alone p last = Y.alone p (Grid.letter A) :=
    Y.stationary p (Grid.letter A) n
  have b : (Y.moved (n+1)).alone p last = (Y.moved 1).alone p (Grid.letter A) := by
    rw [show Y.moved (n+1) = (Y.moved 1).moved n from (s.moved_succ meas n).symm]
    exact (Y.moved 1).stationary p (Grid.letter A) n
  unfold increment projection
  dsimp only [Y,last] at old next first final a b
  linarith only [old,next,first,final,one,two,a,b]

include inj in
theorem telescope (n : ℕ) :
    (s.observed meas).increment p n = n*(s.observed meas).projection p := by
  induction n with
  | zero => simp only [increment,moved_zero,sub_self,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [s.increment_succ meas inj p n,ih,Nat.cast_succ,add_mul,one_mul]

end CutOverlaps.Phase.Presentation
