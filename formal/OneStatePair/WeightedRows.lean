import OneStatePair.PairLaw

/-!
# Conditioned words of different lengths

A weight counts words, not letters. Multiplying it by the length gives
the mass used to average the corresponding per-letter reading. The
sum of word weights divided by the sum of letter weights is the
reciprocal mean length. No monotonicity or support cutoff is needed.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows

open Finset

/-- Repetitions are allowed. Only positive weights will be charged. -/
structure Sample (J : Type*) where
  indices : Finset J
  size : J → ℕ
  weight : J → ℝ
  nonneg : ∀ i ∈ indices, 0 ≤ weight i

variable {J : Type*}

namespace Sample

variable (b : Sample J)

/-- Unnormalized word mass. -/
def words := ∑ i ∈ b.indices, b.weight i

/-- Unnormalized letter mass. -/
def total := ∑ i ∈ b.indices, b.weight i * b.size i

def averageLength := b.total / b.words

def density := b.words / b.total

def blend (x : ℕ → ℝ) :=
  (∑ i ∈ b.indices, b.weight i * b.size i * x (b.size i)) / b.total

/-- This condition involves just the length distribution and no law. -/
def Positive (a : Sample J) : Prop :=
  0 < a.total ∧ ∀ j ∈ a.indices, 0 < a.weight j → 0 < a.size j

theorem words_nn : 0 ≤ b.words := sum_nonneg b.nonneg

theorem total_nn : 0 ≤ b.total :=
  sum_nonneg fun i hi => mul_nonneg (b.nonneg i hi) (Nat.cast_nonneg _)

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

structure Valid (p : Law A) (s t : ℕ) : Prop where
  positive : 0 < b.total
  live : ∀ i ∈ b.indices, 0 < b.weight i →
    0 < b.size i ∧ 0 < mass p s t (b.size i)

theorem words_pos (h : 0 < b.total) : 0 < b.words := by
  by_contra! hn
  have zero := (sum_eq_zero_iff_of_nonneg b.nonneg).mp (le_antisymm hn b.words_nn)
  apply h.ne'
  exact sum_eq_zero fun i hi => by rw [zero i hi, zero_mul]

theorem density_pos (h : 0 < b.total) : 0 < b.density := div_pos (b.words_pos h) h

theorem blend_const (h : 0 < b.total) (r : ℝ) : b.blend (fun _ => r) = r := by
  unfold blend
  rw [← sum_mul]
  exact mul_div_cancel_left₀ r h.ne'

/-- The cost of the short rows is at most a constant times the reciprocal
mean length. All bounds may hold just on the reachable lengths. -/
theorem compare (ok : b.Valid p s t) {N : ℕ} {C ε : ℝ} (c : 0 ≤ C) (e : 0 ≤ ε)
    {x y : ℕ → ℝ}
    (bounded : ∀ m, 0 < m → 0 < mass p s t m → x m ≤ y m + C)
    (late : ∀ m ≥ N, 0 < mass p s t m → x m ≤ y m + ε) :
    b.blend x ≤ b.blend y + ε + b.density * (N*C) := by
  have each (i : J) (hi : i ∈ b.indices) :
      b.weight i * b.size i * x (b.size i) ≤ b.weight i * b.size i * y (b.size i) +
        b.weight i * b.size i * ε + b.weight i * (N*C) := by
    have nn := b.nonneg i hi
    rcases nn.eq_or_lt with zero | pos
    · simp only [← zero,zero_mul,add_zero,le_refl]
    obtain ⟨hm,live⟩ := ok.live i hi pos
    have sz : 0 ≤ (b.size i : ℝ) := Nat.cast_nonneg _
    have sc := mul_nonneg nn sz
    rcases le_total N (b.size i) with le|le
    · rw [← mul_add]
      exact (mul_le_mul_of_nonneg_left (late _ le live) sc).trans
        (le_add_of_nonneg_right (mul_nonneg nn (mul_nonneg (Nat.cast_nonneg N) c)))
    have ub := mul_le_mul_of_nonneg_left (bounded _ hm live) sc
    rw [mul_add] at ub
    refine ub.trans (add_le_add (le_add_of_nonneg_right (mul_nonneg sc e)) ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) c) nn
  have h := div_le_div_of_nonneg_right (sum_le_sum each) ok.positive.le
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul] at h
  simp only [add_div] at h
  rw [show (∑ i ∈ b.indices, b.weight i * b.size i) * ε / b.total = ε from
    mul_div_cancel_left₀ _ ok.positive.ne'] at h
  rw [density, div_mul_eq_mul_div]
  exact h

end Sample

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end

/-!
# The reciprocal mean length controls the error of a mixture

One estimate applies to every competitor, even if chosen using the
sample. For the reverse inequality we first fix the competitor.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows


variable {J I : Type*} {l : Filter I} {b : I → Sample J}
variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

/-- The letter mass must be positive at every sufficiently late sample. -/
structure Long (b : I → Sample J) (p : Law A) (s t : ℕ) (l : Filter I) : Prop where
  valid : ∀ᶠ i in l, (b i).Valid p s t
  sparse : Tendsto (fun i => (b i).density) l (𝓝 0)

theorem long_iff (ok : ∀ᶠ i in l, (b i).Valid p s t) :
    Long b p s t l ↔ Tendsto (fun i => (b i).averageLength) l atTop := by
  have eq (i : I) : ((b i).density)⁻¹ = (b i).averageLength := by
    rw [Sample.density, inv_div, Sample.averageLength]
  constructor
  · intro h
    have gt : Tendsto (fun i => (b i).density) l (𝓝[>] 0) := by
      refine tendsto_inf.mpr ⟨h.sparse, tendsto_principal.mpr ?_⟩
      exact ok.mono fun i hi => (b i).density_pos hi.positive
    exact (gt.inv_tendsto_nhdsGT_zero).congr (fun i => eq i)
  intro h
  refine ⟨ok,?_⟩
  apply h.inv_tendsto_atTop.congr
  intro i
  simp only [Pi.inv_apply,Sample.averageLength,Sample.density,inv_div]

/-- A single exceptional initial interval, shared by all pairs of
readings in the family. -/
theorem Long.compare {U : Type*} (h : Long b p s t l)
    (x y : U → ℕ → ℝ) {C ε : ℝ} (c : 0 ≤ C) (e : 0 < ε)
    (bounded : ∀ m, 0 < m → 0 < mass p s t m → ∀ u, x u m ≤ y u m + C)
    (event : ∀ᶠ m in reachable p s t, ∀ u, x u m ≤ y u m + ε/2) :
    ∀ᶠ i in l, ∀ u, (b i).blend (x u) < (b i).blend (y u) + ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_inf_principal.mp event)
  have small := (h.sparse.mul_const (N*C)).eventually_lt_const
    (show 0 * ((N:ℝ)*C) < ε/2 by simpa only [zero_mul] using half_pos e)
  filter_upwards [h.valid, small] with i ok hi
  intro u
  have bill := (b i).compare (N := N) ok c (half_pos e).le
    (fun m hm live => bounded m hm live u) (fun m hm live => hN m hm live u)
  linarith only [hi, bill]

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

theorem limited (d : Scheme p E) (ν : Measure (Path A)) [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m) :
    d.free ν m / m ≤ symbol A := by
  have h : d.free ν m ≤ logSize (Word A m) :=
    (Report.uniform ν (d.representative m)).2
  rw [log_word] at h
  exact (div_le_iff₀' (by positivity : (0:ℝ)<m)).mpr h

theorem read_limits (d : Scheme p E) {m : ℕ} (hm : 0 < m) (hit : 0 < mass p s t m) :
    0 ≤ read d s t m ∧ read d s t m ≤ symbol A := by
  have ev : p.μ (edge p s t m) ≠ 0 := (ENNReal.toReal_pos_iff.mp hit).1.ne'
  haveI := ProbabilityTheory.cond_isProbabilityMeasure ev
  rw [read_eq d hit]
  exact ⟨div_nonneg (integral_nonneg fun _ => Report.bits_nn _ _ _) (Nat.cast_nonneg _),
    limited d _ hm⟩

theorem Long.lower (h : Long b p s t l) (hs : s ∈ p.active) (ht : t ∈ p.active)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in l, ∀ d : Scheme p E, d.rate < (b i).blend (read d s t) + ε := by
  obtain ⟨_,event⟩ := Rows.uniform hs ht E (half_pos e)
  have core := h.compare (fun (d : Scheme p E) _ => d.rate) (fun d => read d s t)
    (symbol_nn A) e (fun m hm live d =>
      ((d.at_most (by decide : 0 < 1)).trans (limited d _ (by decide : 0 < 1))).trans
        (le_add_of_nonneg_left (read_limits d hm live).1))
    (event.mono fun _ hit d => (hit d).1.le)
  filter_upwards [h.valid,core] with i ok cheap
  intro d
  simpa only [Sample.blend_const _ ok.positive] using cheap d

theorem Long.point (h : Long b p s t l) (hs : s ∈ p.active) (ht : t ∈ p.active)
    (d : Scheme p E) :
    Tendsto (fun i => (b i).blend (read d s t)) l (𝓝 d.rate) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [h.lower hs ht E (sub_pos.mpr hx)] with i hi
    linarith only [hi d]
  intro x hx
  have e := sub_pos.mpr hx
  have lim := (Rows.entropy d hs ht).eventually_lt_const (lt_add_of_pos_right d.rate (half_pos e))
  have core := h.compare (fun _ : Unit => read d s t) (fun _ _ => d.rate) (symbol_nn A) e
    (fun m hm live _ => (read_limits d hm live).2.trans (le_add_of_nonneg_left (rate_nn d)))
    (lim.mono fun _ hm _ => hm.le)
  filter_upwards [h.valid,core] with i ok hi
  have step := hi ()
  rw [Sample.blend_const _ ok.positive] at step
  linarith only [step]

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end
