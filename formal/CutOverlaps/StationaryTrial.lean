import CutOverlaps.Recovery
import CutOverlaps.GridPlot

/-! A trial with the actual grid reports of one stationary
process. Its hypotheses use deterministic lists and probabilities
of exceptional events, with no per-letter entropy assumptions. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Cells Components

universe uX uS

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A} {ν : ι → Measure (Future A)}
    [∀ i, IsProbabilityMeasure (ν i)] {ε η C β : ℝ} {b N q : ℕ}
    {e : Ends p ν ε η} {F V : Cells (Path A)} {g : Scales A}

structure StationaryTrial (g : Scales A) (e : Ends p ν ε η)
    (b N : ℕ) (F V : Cells (Path A)) (C β : ℝ) (q : ℕ) where
  j : ι
  a : Selection e j b N β
  n : ℕ
  len : a.m ≤ n
  size : ((b+n:ℕ):ℝ) ≤ C*N
  Y : Cells (Path A)
  after : ∀ x, later b (Y.atPoint x)
  rough : Lists (g.atLevel (mid N)) (F.pair (((continuation A b n).pair (blank _)).pair Y)) q
  recovery : ∀ i < b+n, Nonempty (Recovery g p N i q C)
  S : Type uS
  [ms : MeasurableSpace S]
  aux : Measure S
  [prob : IsProbabilityMeasure aux]
  flag : Cells (Path A × S)
  binary : flag.parts.card ≤ 2
  pieces : Pieces.{uX,_,_,_} a aux F V
    (((((continuation A b n).read measurable_fst).pair
      ((blank (Path A)).read measurable_fst)).pair
      ((g.atLevel (fine N)).read measurable_fst)).pair flag)

attribute [instance] StationaryTrial.ms StationaryTrial.prob

theorem StationaryTrial.plot (s : StationaryTrial.{uX,uS,_,_} g e b N F V C β q)
    (hC : 0 ≤ C) (hq : 0 < q) :
    Nonempty (Plot.{uX,uS,_,_} e b N F V (allowance C q)
      (drop (g.profile p (allowance C q) (hC.trans (allowance_length hq _))) N) β) := by
  let K := allowance C q
  have hk := hC.trans (allowance_length hq _)
  have size : ((b+s.n:ℕ):ℝ) ≤ K*N :=
    s.size.trans (mul_le_mul_of_nonneg_right (allowance_length hq _) (Nat.cast_nonneg _))
  have loss := recovery_total hC hq s.size s.recovery
  obtain ⟨m,⟨t⟩⟩ := static_trace g p N s.len s.Y hk size loss
  let view := staticView g N m b s.len s.Y
  let law := fst_law s.aux p.law
  refine ⟨{
    j := s.j
    a := s.a
    S := s.S
    shiftLaw := s.aux
    v := view.lift law.measurable
    directions := staticDirections g N m s.len s.Y s.after
    short := rfl
    trace := t.lift law
    rough := ?_
    flag := s.flag
    binary := s.binary
    pieces := s.pieces }⟩
  have upper := s.rough.price s.a.sample hq MeasurableSet.univ
  rw [probReal_univ,one_mul] at upper
  let R := F.pair (((continuation A b s.n).pair (blank _)).pair s.Y)
  change entropy (s.a.sample.prod s.aux) univ
    ((g.atLevel (mid N)).read measurable_fst) (R.read measurable_fst) ≤ K
  rw [read_entropy,(fst_law s.aux s.a.sample).map_eq]
  exact upper.trans (allowance_rough hC hq)

end CutOverlaps.Grid
