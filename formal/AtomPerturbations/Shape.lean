import AtomPerturbations.Gaps
import AtomPerturbations.Multiplicity

/-! First differing shape data from the unscaled gap list and the entire tail. -/

noncomputable section
namespace AtomPerturbations

/-- The first order of disagreement, starting at d. -/
def FirstDifference {α : Type*} (d : ℕ) (f g : ℕ → α) (n : ℕ) : Prop :=
  d ≤ n ∧ f n ≠ g n ∧ ∀ j, d ≤ j → j < n → f j = g j

theorem first_difference {α : Type*} {f g : ℕ → α} {d : ℕ}
    (h : ¬∀ j, d ≤ j → f j = g j) : ∃! n, FirstDifference d f g n := by
  classical
  have hp : ∃ j, d ≤ j ∧ f j ≠ g j := by
    by_contra hc
    exact h fun j hj => Classical.byContradiction fun hne => hc ⟨j, hj, hne⟩
  obtain ⟨hn, he⟩ := Nat.find_spec hp
  have hmin : ∀ j, d ≤ j → j < Nat.find hp → f j = g j :=
    fun j hj hlt => Classical.byContradiction fun hne => Nat.find_min hp hlt ⟨hj, hne⟩
  refine ⟨Nat.find hp, ⟨hn, he, hmin⟩, ?_⟩
  rintro j ⟨hj, hn', hm⟩
  exact le_antisymm (le_of_not_gt fun hlt => he (hm _ hn hlt))
    (Nat.find_min' hp ⟨hj, hn'⟩)

namespace Tail

/-- The total fixes the diffuse remainder once all positive atoms are identified. -/
theorem matches_of_total_of_powers {x y : Tail} {k : ℕ} (hk : 1 ≤ k)
    (ht : x.total = y.total) (h : ∀ j, k ≤ j → x.power j = y.power j) :
    x.Matches y := by
  obtain ⟨e, he⟩ := equiv_of_powers hk h
  have hm : x.mass = y.mass := by
    simpa only [mass, he] using e.tsum_eq y.size
  rw [total, total, hm] at ht
  exact ⟨add_right_cancel ht, e, he⟩

theorem matches_iff {x y : Tail} : x.Matches y ↔ ∀ j, 1 ≤ j → x.moment j = y.moment j := by
  refine ⟨fun h j _ => h.moment_eq j, fun h => ?_⟩
  apply matches_of_total_of_powers (k := 2) (by decide)
  · simpa [moment] using h 1 le_rfl
  · intro j hj
    simpa [moment, show j ≠ 1 by omega] using h j (by omega)

/-- Section 5, first assertion of the tail separation corollary. -/
theorem first_power_difference {x y : Tail} (ht : x.total = y.total)
    (hne : ¬x.Matches y) : ∃! n, FirstDifference 2 x.power y.power n :=
  first_difference fun h => hne (matches_of_total_of_powers (by decide : 1 ≤ 2) ht h)

end Tail

/-- The unscaled perturbation at a reference list of m unit ratios. -/
structure Shape (m : ℕ) where
  gap : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ gap i
  tail : Tail

namespace Shape

variable {m : ℕ} {x y : Shape m}

/-- Equality modulo permutations of gaps, and relabelling and zero padding of the tail. -/
def Matches (x y : Shape m) : Prop :=
  gaps x.gap = gaps y.gap ∧ x.tail.Matches y.tail

/-- Data in Section 6. Beyond m the first component is omitted by setting it to zero. -/
def data (x : Shape m) (n : ℕ) : ℝ × ℝ :=
  (if n ≤ m then gapMoment x.gap n else 0, x.tail.moment n)

theorem matches_iff_data : x.Matches y ↔ ∀ n, 1 ≤ n → x.data n = y.data n := by
  constructor
  · rintro ⟨hg, ht⟩ n _
    simp only [data, gapMoment_congr hg, ht.moment_eq]
  · intro h
    refine ⟨gaps_of_moments ?_, Tail.matches_iff.mpr ?_⟩
    · intro n hn hnm
      simpa only [data, if_pos hnm] using congrArg Prod.fst (h n hn)
    · exact fun n hn => congrArg Prod.snd (h n hn)

/-- Section 6. Any two distinct perturbations have a unique first data index. -/
theorem first_data_difference (h : ¬x.Matches y) :
    ∃! n, FirstDifference 1 x.data y.data n :=
  first_difference fun h' => h (matches_iff_data.mpr h')

end Shape
end AtomPerturbations
