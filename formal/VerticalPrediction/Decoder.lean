import VerticalPrediction.Blocks

/-!
# Summable mistakes force a countable support

A decoder predicts the immediately preceding bit from n future bits.
The decoder may depend freely on n. Starting with a fixed terminal
word, recursively construct a single candidate prefix at each depth.
-/

namespace VerticalPrediction

open MeasureTheory Filter
noncomputable section

abbrev Decoder := ℕ → ℤ → ℤ

def mistakes (μ : Measure ℝ) (d : Decoder) (n : ℕ) :=
  μ.real {x | d n (cell n (shift 1 x)) ≠ cell 1 x}

def candidates (d : Decoder) (s : ℕ) : ℕ → Finset ℤ
  | 0 => Finset.Ico 0 (2^s)
  | k+1 => (candidates d s k).image (fun i => 2^(s+k) * d (s+k) i + i)

lemma candidate_count (d : Decoder) (s k : ℕ) :
    (candidates d s k).card ≤ (candidates d s 0).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [candidates]
    exact Finset.card_image_le.trans ih

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {d : Decoder}

lemma candidate_mass (h : MeasurePreserving (shift 1) μ μ) (d : Decoder) (s k : ℕ) :
    μ.real {x | cell (s+k) x ∉ candidates d s k} ≤
      ∑ j ∈ Finset.range k, mistakes μ d (j+s) := by
  induction k with
  | zero =>
    have he : {x | cell (s+0) x ∉ candidates d s 0} = ∅ := by
      ext x
      simp [candidates, cell_bounds]
    rw [he]
    simp
  | succ k ih =>
    let A := {x | cell (s+k) x ∉ candidates d s k}
    let B := {x | d (s+k) (cell (s+k) (shift 1 x)) ≠ cell 1 x}
    have ha : MeasurableSet A :=
      ((candidates d s k).measurableSet.preimage (cell_measurable _)).compl
    have hi : {x | cell (s+k.succ) x ∉ candidates d s k.succ} ⊆
        shift 1 ⁻¹' A ∪ B := by
      intro x hx
      by_contra hb
      have hgood : cell (s+k) (shift 1 x) ∈ candidates d s k :=
        not_not.mp (fun hh => hb (Or.inl hh))
      have he : d (s+k) (cell (s+k) (shift 1 x)) = cell 1 x :=
        not_not.mp (fun hh => hb (Or.inr hh))
      apply hx
      rw [candidates]
      refine Finset.mem_image.mpr ⟨_,hgood,?_⟩
      rw [he, show s+k.succ = 1+(s+k) by omega, cell_split 1 (s+k)]
    rw [Finset.sum_range_succ, Nat.add_comm k s]
    refine (measureReal_mono hi).trans ((measureReal_union_le _ _).trans ?_)
    rw [h.measureReal_preimage ha.nullMeasurableSet]
    exact add_le_add ih le_rfl

theorem mistake_tail (h : MeasurePreserving (shift 1) μ μ)
    (hs : Summable (mistakes μ d)) (s : ℕ) :
    μ.real (diffuse μ) ≤ ∑' j : ℕ, mistakes μ d (j+s) := by
  refine finite_cover (N := (candidates d s 0).card) ?_
  filter_upwards [eventually_ge_atTop s] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨_,candidate_count d s k,(candidate_mass h d s k).trans ?_⟩
  exact ((summable_nat_add_iff s).mpr hs).sum_le_tsum _
    (fun _ _ => measureReal_nonneg)

theorem decoder_atomic (h : MeasurePreserving (shift 1) μ μ)
    (hs : Summable (mistakes μ d)) :
    ∃ S : Set ℝ, S.Countable ∧ μ Sᶜ = 0 := by
  refine countable_support h (le_antisymm ?_ measureReal_nonneg)
  exact ge_of_tendsto (tendsto_sum_nat_add (mistakes μ d))
    (Eventually.of_forall (mistake_tail h hs))

end
end VerticalPrediction
