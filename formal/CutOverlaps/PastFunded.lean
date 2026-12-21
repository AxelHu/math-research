import CutOverlaps.PastDiscount

/-! Pick the number of blocks by a deterministic time budget,
with a strict slack over the genuine Lyapunov mean. Fixed end
costs and integer rounding do not affect the asymptotics. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Components Finset
variable {A : Type*} {a : ℕ} (g : Word A a → ℝ)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A)
open Transfer
variable {K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

def funded (s : A → RatioMark K) (L d : ℕ) (t b : ℝ) (k : ℕ) :=
  {x | Natural.L s (k/L*a) x + d ≤ k ∧
    b + t*k + bill g (k/L) x ≤ information p (k/L*a) x}

omit [Nonempty A] in
theorem funded_meas (s : A → RatioMark K) (L d : ℕ) (t b : ℝ) (k : ℕ) :
    MeasurableSet (funded g p s L d t b k) := by
  apply Angles.cells_measurable (words A (k/L*a))
  intro x hx y hy
  change block 0 (k/L*a) y = block 0 (k/L*a) x at hy
  unfold funded Natural.L
  rw [Set.mem_setOf_eq,multiply_depends s _ hy,bill_equal g hy,information_depends p _ hy]
  exact hx

include r in
omit [Nonempty A] in
theorem typical_time (ha : 0 < a) {L : ℕ} (speed : a * Natural.chi p s < L)
    (d : ℕ) : ∀ᵐ x ∂p.law, ∀ᶠ m : ℕ in atTop,
      Natural.L s (m*a) x + d ≤ m*L := by
  obtain ⟨v,low,high⟩ := exists_between speed
  obtain ⟨m₀,_,cost⟩ := Frames.Pace.stretch d (sub_pos.mpr high)
  filter_upwards [Natural.clock_limit r p] with x hx
  have h := batch_limit (F := fun n => (Natural.L s n x:ℝ)) ha hx
  filter_upwards [h.eventually_lt_const low,eventually_gt_atTop 0,eventually_ge_atTop m₀]
    with m hm live large
  have e := (div_lt_iff₀ (show 0 < (m:ℝ) by exact_mod_cast live)).mp hm
  have b := cost.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr large) (sub_pos.mpr high).le)
  exact_mod_cast (show (Natural.L s (m*a) x:ℝ) + d ≤ m*(L:ℝ) by linarith only [e,b])

include r in
theorem typically_funded (ha : 0 < a) (nn : ∀ w, 0 ≤ g w)
    {L : ℕ} (pos : 0 < L) (speed : a * Natural.chi p s < L)
    {t : ℝ} (ht : 0 ≤ t) (gain : t*L+averagePrice g p < a*Information.sourceRate p)
    (d : ℕ) (b : ℝ) :
    ∀ᵐ x ∂p.law, ∀ᶠ k in atTop, x ∈ funded g p s L d t b k := by
  obtain ⟨z,lo,hi⟩ := exists_between
    (show t*L < a*Information.sourceRate p - averagePrice g p by linarith only [gain])
  obtain ⟨m₀,_,need⟩ := Frames.Pace.stretch (b+t*L) (sub_pos.mpr lo)
  have large : Tendsto (fun k : ℕ => k/L) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n*L)] with k hk
    exact (Nat.le_div_iff_mul_le pos).mpr hk
  filter_upwards [typical_time p r ha speed d,
    typical_discount g p ha nn (show z+_ < _ by linarith only [hi])] with x dur price
  filter_upwards [large.eventually dur,large.eventually price,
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

end CutOverlaps.Dictionary.Past
