import CutOverlaps.DynamicBudget

/-! Use the true clock and the true information at the same
terminal prefix. Before charging the dynamic bill, reserve
a deterministic credit per completed block. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
open Components Transfer
variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {a j : ℕ}
variable [Nonempty A] {K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

theorem batches {L : ℕ} (pos : 0 < L) :
    Tendsto (fun k : ℕ => k/L) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n*L)] with k hk
  exact (Nat.le_div_iff_mul_le pos).mpr hk

def reserved (s : A → RatioMark K) (a L d : ℕ) (t H ζ b : ℝ) (k : ℕ) :=
  funded (a := a) (basePrice p H) p s L d t (b-ζ*a*(k/L:ℕ)) k

include r in
theorem typical_reserve (ha : 0 < a) {H : ℝ} (nn : 0 ≤ H)
    {L : ℕ} (pos : 0 < L) (speed : a * Natural.chi p s < L)
    {t ζ : ℝ} (ht : 0 ≤ t)
    (gain : t*L-ζ*a+averagePrice (a := a) (basePrice p H) p < a*Information.sourceRate p)
    (d : ℕ) (b : ℝ) :
    ∀ᵐ x ∂p.law, ∀ᶠ k in atTop, x ∈ reserved p s a L d t H ζ b k := by
  obtain ⟨z,lo,hi⟩ := exists_between
    (show t*L-ζ*a < a*Information.sourceRate p - averagePrice (a := a) (basePrice p H) p
      by linarith only [gain])
  obtain ⟨m₀,_,need⟩ := Frames.Pace.stretch (b+t*L) (sub_pos.mpr lo)
  have large := batches pos
  filter_upwards [typical_time p r ha speed d,
    typical_discount (a := a) (basePrice p H) p ha (base_nonneg p nn)
      (show z+_ < _ by linarith only [hi])] with x dur cost
  filter_upwards [large.eventually dur,large.eventually cost,
    large.eventually (eventually_ge_atTop m₀)] with k h q le
  refine ⟨h.trans (Nat.div_mul_le_self _ _),?_⟩
  have carry : (k:ℝ) < ((k/L:ℕ):ℝ)*L + L := by
    exact_mod_cast (show k < k/L*L+L by
      have v := Nat.mod_lt k pos
      have e := Nat.mod_add_div k L
      rw [Nat.mul_comm L] at e
      omega)
  have rooms := need.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (sub_pos.mpr lo).le)
  linarith only [q,rooms,mul_le_mul_of_nonneg_left carry.le ht]

omit [Nonempty A] in
theorem earns_meas (b : ι → Word A a → ℝ) (u : Policy A ι a) (ζ : ℝ) (m : ℕ) :
    MeasurableSet {x | ζ*a*m ≤ bill b u m x} := by
  apply Angles.cells_measurable (words A (m*a))
  intro x hx y hy
  change block 0 (m*a) y = block 0 (m*a) x at hy
  rw [Set.mem_setOf_eq,bill_equal b u hy]
  exact hx

end CutOverlaps.Dictionary.Past.Dynamic
