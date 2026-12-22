import CutOverlaps.PairLength

/-! Conversion of the one-step increment to the hypotheses of
the finite sampling construction, with a common choice of lengths,
words, and summands for all coded inputs. -/

noncomputable section
open Set Filter MeasureTheory MobiusOverlaps.Cuts

namespace CutOverlaps.Line.SwapPair
open TestGeometry GroupGain Components

variable {A : Type*} [Nonempty A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : A → ℝ → ℝ} (q : SwapPair f)

theorem packets (sys : Interval f) (p : Process A) (r : Realized f segment Unit)
    (inc : q.Increments p) : GroupGain.Hypothesis r p q.word := by
  obtain ⟨d⟩ := sys.word_data
  intro δ pos
  have tiny : min δ (1/2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨c,hc,C,step⟩ := inc _ (lt_min pos (by norm_num)) tiny
  refine ⟨c,hc,?_⟩
  intro n _
  obtain ⟨D,upper⟩ := Packets.lengths d n C
  refine ⟨D,?_⟩
  filter_upwards [step,eventually_gt_atTop 0] with L gain hL
  obtain ⟨b,big,size,close,error⟩ := upper L hL
  refine ⟨b,size,Packets.term f q.word b,?_,?_,?_⟩
  · intro a
    have e : (fun x => Packets.term f q.word b a false x - Packets.term f q.word b a true x) =
        (fun x : Word A b => q.signal a.1 (product f x (product f a.2 0))) :=
      funext (Packets.gap sys q a)
    rw [e]
    intro Y _ _ _ μ _ x small
    exact gain b big a.1 _ (Swap.forward sys a.2 origin) μ x (small.trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) (Nat.cast_nonneg L)))
  · intro y u v same
    exact (Packets.tight sys d q.word u v same (r.coded y)).trans close
  intro y
  obtain ⟨offset,bound⟩ := Packets.coded_recovery sys d q.word r b n y
  exact ⟨offset,fun w => (bound w).trans error⟩

end CutOverlaps.Line.SwapPair
