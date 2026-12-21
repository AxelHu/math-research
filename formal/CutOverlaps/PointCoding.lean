import CutOverlaps.PointRecovery
import CutOverlaps.Presentation
import CutOverlaps.FinitePast

/-! The coded point at the start of a word and its tail point
determine each other once the spelling is disclosed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Cells Components

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)

def observed (meas : Measurable s.point) : Observation (Path A) X :=
  ⟨s.point,meas⟩

theorem moved_succ (n : ℕ) :
    ((s.observed meas).moved 1).moved n = (s.observed meas).moved (n+1) := by
  have eq : shift (A := A) 1 ∘ shift n = shift ((n+1:ℕ):ℤ) := by
    funext x j
    simp only [Function.comp_apply,shift]
    congr 1
    omega
  unfold Observation.moved
  congr 1
  exact congrArg ((s.observed meas).value ∘ ·) eq

variable [CompactSpace X] [BorelSpace X]

omit [MeasurableSpace A] [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
theorem injective_word (inj : ∀ a, Function.Injective (f a).map)
    (n : ℕ) (x : Path A) : Function.Injective (multiply f n x).map := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact ih.comp (inj (x n))

variable [MeasurableSingletonClass A] [Fintype A]
    (inj : ∀ a, Function.Injective (f a).map) (p : Process A)

include inj in
theorem last_letter (P : Cells (Path A)) (n : ℕ) :
    ((s.observed meas).moved n).cost p.law P (Grid.moved (Grid.letter A) n) =
      ((s.observed meas).moved (n+1)).cost p.law P (Grid.moved (Grid.letter A) n) := by
  refine Observation.branch_eq p.law P (fun x : Path A => x n)
    (fun _ _ h => Grid.mem_letter.mp h) (fun a => (f a).map)
    (fun a => ((f a).map.continuous.isClosedEmbedding (inj a)).measurableEmbedding) ?_
  intro x
  have eq := s.step (shift n x)
  have next : shift 1 (shift n x) = shift ((n+1:ℕ):ℤ) x := by
    funext j
    simp only [shift]
    congr 1
    omega
  rw [next,show shift n x 0 = x n by simp [shift]] at eq
  exact eq.symm

include inj in
theorem first_word [Nonempty A] (P : Cells (Path A)) (n : ℕ) :
    (s.observed meas).cost p.law P (words A n) =
      ((s.observed meas).moved n).cost p.law P (words A n) := by
  let a (w : Word A n) := multiply f n (extend w)
  refine Observation.branch_eq p.law P (block 0 n)
    (fun _ _ h => h) (fun w => (a w).map)
    (fun w => ((a w).map.continuous.isClosedEmbedding
      (injective_word inj n (extend w))).measurableEmbedding) ?_
  intro x
  have e : a (block 0 n x) = multiply f n x := multiply_depends f n (read_extend _)
  dsimp only
  rw [e]
  exact (s.word n x).symm

end CutOverlaps.Phase.Presentation
