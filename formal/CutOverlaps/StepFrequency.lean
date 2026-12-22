import CutOverlaps.StepCrossings

/-! A positive expected number of profitable sites. The bad
cylinders are estimated at deterministic lengths only. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Step
open Continuations Phase

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {β κ η : ℝ} {a m D : ℕ} {p : Process A} {U : Finset ℕ}

def rejected (p : Process A) (a : ℕ) (κ : ℝ) (j : ℕ) :=
  prefixEvent (b := j+1) (fun v => ¬ p.good a κ v)

omit [Nonempty A] in
theorem rejected_meas (p : Process A) (a : ℕ) (κ : ℝ) (j : ℕ) :
    MeasurableSet (rejected p a κ j) := prefix_measurable _

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem cover_cost (slow : ∀ w : Path A, Drop (scale g Z w) D) (pos : 0 ≤ β)
    (start : ∀ w : Path A, ∀ u ∈ U, β * period u < scale g Z w 0)
    (finish : ∀ w : Path A, ∀ u ∈ U, scale g Z w m ≤ β * period u) (w : Path A) :
    (U.card : ℝ) ≤ (∑ j ∈ Finset.range m, weight p a κ g Z β U j w) +
      D * ∑ j ∈ Finset.range m, bit (rejected p a κ j) w := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine (crossings U (start w) (finish w)).trans (Finset.sum_le_sum fun j _ => ?_)
  unfold weight
  split
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (bit_nonneg _ _))
  next bad =>
    have mem : w ∈ rejected p a κ j := bad
    rw [bit,indicator_of_mem mem,Pi.one_apply,mul_one,zero_add]
    exact Nat.cast_le.mpr (multiplicity (slow w) pos j U)

theorem frequency (slow : ∀ w : Path A, Drop (scale g Z w) D) (pos : 0 ≤ β)
    (start : ∀ w : Path A, ∀ u ∈ U, β * period u < scale g Z w 0)
    (finish : ∀ w : Path A, ∀ u ∈ U, scale g Z w m ≤ β * period u)
    (tail : ∀ n, p.law.real (prefixEvent (b := n) (fun v => ¬ p.good a κ v)) ≤ η) :
    U.card - D*(m*η) ≤
      ∫ w, ∑ j ∈ Finset.range m, weight p a κ g Z β U j w ∂p.law := by
  have err (j : ℕ) (_ : j ∈ Finset.range m) :=
    bit_integrable p.law (rejected_meas p a κ j)
  have it (j : ℕ) (_ : j ∈ Finset.range m) :
      Integrable (weight p a κ g Z β U j) p.law :=
    (weight_seen j).integrable p.law
  have h := integral_mono (μ := p.law) (integrable_const (U.card:ℝ))
    ((integrable_finset_sum _ it).add ((integrable_finset_sum _ err).const_mul (D:ℝ)))
    (cover_cost (p := p) (a := a) (κ := κ) slow pos start finish)
  simp only [Pi.add_apply] at h
  rw [integral_const,probReal_univ,one_smul,integral_add (integrable_finset_sum _ it)
      ((integrable_finset_sum _ err).const_mul _),integral_const_mul,
      integral_finset_sum _ err] at h
  refine sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl ?_))
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.range m)
    (fun j _ => (bit_mean p.law (rejected_meas p a κ j)).trans_le (tail (j+1)))
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hsum

end CutOverlaps.Step
