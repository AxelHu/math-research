import CutOverlaps.SignalTruncation

/-! Transfer the information bound from the source law, even
when the lengths, flags and grid observations vary with n. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Signal
open Cells Grid

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A}
    {Q : ℕ → Measure (Path A)} [∀ n, IsProbabilityMeasure (Q n)]
    {O R : ℕ → Cells (Path A)}

theorem transfer (ac : FamilyAC p.law Q)
    (small : Tendsto (fun n => cmi p.law (words A n) (O n) (R n) / n) atTop (𝓝 0)) :
    Tendsto (fun n => cmi (Q n) (words A n) (O n) (R n) / n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ neg => Eventually.of_forall fun _ =>
    neg.trans_le (div_nonneg (cmi_nonneg _ _ _ _) (Nat.cast_nonneg _)),?_⟩
  intro ε pos
  let B := symbolBits (Fintype.card A)
  have nn : 0 ≤ B := div_nonneg (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos))) log_two_pos.le
  let η := ε/(B+1)
  have live : 0 < η := by unfold η; positivity
  have cheap : η*B < ε := by
    have base : η*(B+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [base,live]
  obtain ⟨D,good,cost⟩ := cutoff ac live
  have decay : Tendsto (fun n : ℕ => (1/Real.log 2)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := (((small.add decay).const_mul D).add_const (η*B)).add decay
  simp only [add_zero,mul_zero,zero_add] at lim
  filter_upwards [lim.eventually (gt_mem_nhds cheap),eventually_gt_atTop 0] with n lt hn
  have bound := truncate (ac.ac n) good.le (cost n) Fintype.card_pos
    (First.spellings (show (words A n).refines (words A n) from fun _ => Subset.rfl) (R n))
    (O n)
  rw [First.bit_count] at bound
  have pn := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  refine lt_of_le_of_lt ((div_le_div_of_nonneg_right bound pn.le).trans ?_) lt
  change _ ≤ D*(cmi p.law (words A n) (O n) (R n) / n + (1/Real.log 2)/n) +
    η*B + (1/Real.log 2)/n
  unfold B
  exact le_of_eq (by field_simp)

end CutOverlaps.Signal
