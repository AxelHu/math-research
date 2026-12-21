import CutOverlaps.LagClock

/-! Direct comparison of the integer clocks. The
multiplicity is bounded by the ceiling of the reciprocal
of the shortest step, with no accumulation of rounding
errors along the path. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

variable {A : Type*} {i j b K : ℕ} {τ : A → ℝ}
    {z : Path A × Path A} {J : Finset ℕ}

def Pace (τ : A → ℝ) (K : ℕ) := ∀ a, 1 ≤ (K:ℝ)*τ a

theorem travel (scale : Pace τ K) (z : Path A × Path A)
    (late : b ≤ i) (le : i ≤ j) :
    (j:ℝ) - i ≤ K * (time τ (aligned b j z) j - time τ (aligned b i z) i) := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Nat.cast_succ,reading_succ τ z (late.trans hj)]
    linarith only [ih,scale (z.2 ((b:ℤ)-j-1))]

theorem span (scale : Pace τ K) (late : b ≤ i) (le : i ≤ j)
    (same : tick τ (aligned b i z) i = tick τ (aligned b j z) j) :
    j < i + K := by
  have wide := travel scale z late le
  unfold tick at same
  have hi := Int.ceil_lt_add_one (time τ (aligned b i z) i)
  rw [same] at hi
  have bound := (Int.le_ceil (time τ (aligned b j z) j)).trans_lt hi
  have pos : 0 < (K:ℝ) := by
    by_contra! bad
    have zero := le_antisymm bad (Nat.cast_nonneg _)
    have h := scale (z.1 0)
    rw [zero,zero_mul] at h
    norm_num at h
  have lt : (j:ℝ) < i + K := by
    linarith only [wide,mul_lt_mul_of_pos_left bound pos]
  exact_mod_cast lt

theorem multiplicity (scale : Pace τ K) (late : ∀ i ∈ J, b ≤ i)
    (same : ∀ i ∈ J, ∀ j ∈ J, tick τ (aligned b i z) i = tick τ (aligned b j z) j) :
    J.card ≤ K := by
  by_cases live : J.Nonempty
  · let i := J.min' live
    have hi : i ∈ J := J.min'_mem live
    have sub : J ⊆ Ico i (i+K) := by
      intro j hj
      have le : i ≤ j := min'_le _ _ hj
      exact mem_Ico.mpr ⟨le,span scale (late i hi) le (same i hi j hj)⟩
    simpa using card_le_card sub
  simp [not_nonempty_iff_eq_empty.mp live]

end CutOverlaps.Lags
