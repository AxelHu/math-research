import CutOverlaps.RatioBill

/-! Scalar multiplication can never increase the entropy
rate of exact linear products. For nonzero letters the
two rates coincide. -/

noncomputable section
open Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Similarity

theorem negligible (a : ℝ) :
    Tendsto (fun n : ℕ => a * (Real.log (n+1)/Real.log 2) / n) atTop (𝓝 0) := by
  have high : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => Real.log (n+1)/n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,←sub_eq_add_neg,add_sub_cancel_right] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp high
  have lim := (tendsto_const_nhds (x := a / Real.log 2)).mul small
  rw [mul_zero] at lim
  exact lim.congr (fun _ => by ring)

variable {A M N E : Type*} [MeasurableSpace A] [Nonempty A]
    [MeasurableSingletonClass A] [Fintype A] [Monoid M] [Monoid N]
    [AddCommMonoid E] [Module ℝ E]

theorem comparison (p : Process A) {f : A → M} {g : A → N}
    (read : ∀ n, ((productLabel f n).pair (counts A n)).refines (productLabel g n)) :
    rateOf g p ≤ rateOf f p := by
  have lim := (rate_limit f p).add (negligible (Fintype.card A))
  rw [add_zero] at lim
  refine le_of_tendsto_of_tendsto (rate_limit g p) lim (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [←add_div]
  exact div_le_div_of_nonneg_right
    ((entropy_two p (read n)).trans (add_le_add le_rfl (price p n))) (Nat.cast_nonneg _)

theorem rate_le (p : Process A) (r : A → ℝ) (U : A → Module.End ℝ E) :
    rateOf (parts r U) p ≤ rateOf U p :=
  comparison p (determine r U)

theorem rate_eq (p : Process A) {r : A → ℝ} (live : ∀ a, r a ≠ 0)
    (U : A → Module.End ℝ E) : rateOf (parts r U) p = rateOf U p :=
  le_antisymm (rate_le p r U) (comparison p (recover live U))

end CutOverlaps.Dictionary.Similarity
