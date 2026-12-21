import CutOverlaps.PrefixGain

/-! For each fixed block, choose one fixed finite reading of
the coded point. Its information about the block is within one
bit of the information of the full point. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Cells Components Observation Chunk

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)
    (inj : ∀ a, Function.Injective (f a).map) (p : Process A)

include inj in
theorem witness (m : ℕ) :
    ∃ R : Cells X, m*(s.observed meas).projection p - 1 ≤
      entropyOf p (words A m) -
        entropy p.law univ (words A m) ((s.observed meas).read R) := by
  let Y := s.observed meas
  obtain ⟨R,h⟩ := Y.near_cost p.law (words A m) (trivialCells A) zero_lt_one
  rw [pair_trivial] at h
  have q := s.telescope meas inj p m
  rw [Observation.increment] at q
  have le := (Y.moved m).alone_le p (words A m)
  change _ < Y.alone p (words A m)+1 at h
  dsimp only [Y] at h le
  exact ⟨R,by linarith only [h,q,le]⟩

end CutOverlaps.Phase.Presentation

namespace CutOverlaps.Chunk
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] (p : Process A)

theorem total (Z : Cells (Path A)) (m k : ℕ) (pos : 0 < m) (v : ℝ)
    (step : ∀ n < k*m, gain p Z n + v ≤ gain p Z (n+m)) :
    k*v ≤ entropyOf p Z := by
  have lower : ∀ i ≤ k, i*v ≤ gain p Z (i*m) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.cast_zero,zero_mul]
      exact cmi_nonneg p.law _ _ _
    | succ i ih =>
      intro le
      rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
      exact (add_le_add (ih (by omega)) le_rfl).trans
        (step _ (Nat.mul_lt_mul_of_pos_right le pos))
  exact (lower k le_rfl).trans (cmi_le_entropy p.law _ _ _)

end CutOverlaps.Chunk
