import CutOverlaps.Flags
import CutOverlaps.Ambiguity

/-! Joint accounting for all targets. The information prices of
both the good-event flag and the tree report telescope through
the full preceding products, even though only the refined labels
are being predicted. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {B E : Set Ω} {X C Y R Z : Cells Ω}

def potential (hB : MeasurableSet B) (Z Y : Cells Ω) :=
  entropy μ univ (flag B hB) Y + entropy μ B Z Y

theorem potential_nonneg (hB : MeasurableSet B) (Z Y : Cells Ω) :
    0 ≤ potential μ hB Z Y :=
  add_nonneg (entropy_nonneg μ MeasurableSet.univ _ _) (entropy_nonneg μ hB _ _)

omit [IsFiniteMeasure μ] in
theorem pay_pair {f : Ω → ℝ} (hf : Integrable f μ)
    (hB : MeasurableSet B) (hE : MeasurableSet E) :
    (∫ x, (bit B x + bit E x) * f x ∂μ) =
      (∫ x in B, f x ∂μ) + ∫ x in E, f x ∂μ := by
  have a : (fun x => (bit B x + bit E x) * f x) =
      fun x => B.indicator f x + E.indicator f x := by
    funext x
    by_cases b : x ∈ B <;> by_cases e : x ∈ E <;> simp [bit,b,e,add_mul]
  rw [a,integral_add (hf.indicator hB) (hf.indicator hE),
    integral_indicator hB,integral_indicator hE]

theorem step (hB : MeasurableSet B) (hE : MeasurableSet E)
    (coarse : Y.refines C) (past : R.refines Y) (fine : R.refines X)
    (decoder : Decoder B E X (Y.pair Z))
    (pos : ∀ x, 0 ≤ score μ univ X C x) :
    entropy μ univ X Y ≤ (potential μ hB Z Y - potential μ hB Z R) +
      ∫ x, (bit Bᶜ x + bit E x) * score μ univ X C x ∂μ := by
  have a := reveal μ hB X Y R past fine
  have b := gain μ hB X Y Z R past fine
  have c := predict μ hB.compl MeasurableSet.univ (subset_univ _) X coarse
  have d := ambiguity_prediction μ hB hE decoder ((Y.fst Z).trans coarse) pos
  rw [pay_pair μ (score_integrable μ _ _ _) hB.compl hE]
  unfold potential
  linarith only [a,b,c,d]

theorem chain (k : ℕ) (hB : MeasurableSet B) (Z : Cells Ω)
    (X C Y : ℕ → Cells Ω) (E : ℕ → Set Ω)
    (meas : ∀ i < k, MeasurableSet (E i))
    (coarse : ∀ i < k, (Y i).refines (C i))
    (past : ∀ i < k, (Y (i+1)).refines (Y i))
    (fine : ∀ i < k, (Y (i+1)).refines (X i))
    (decoder : ∀ i < k, Decoder B (E i) (X i) ((Y i).pair Z))
    (pos : ∀ i < k, ∀ x, 0 ≤ score μ univ (X i) (C i) x) :
    (∑ i ∈ Finset.range k, entropy μ univ (X i) (Y i)) ≤
      μ.real univ + entropy μ B Z (Y 0) +
        ∑ i ∈ Finset.range k, ∫ x, (bit Bᶜ x + bit (E i) x) *
          score μ univ (X i) (C i) x ∂μ := by
  let v := fun i => potential μ hB Z (Y i)
  have a : ∑ i ∈ Finset.range k, (v i - v (i+1)) = v 0 - v k := by
    have d := Finset.sum_range_sub v k
    rw [Finset.sum_sub_distrib] at d ⊢
    linarith only [d]
  have b : v 0 - v k ≤ μ.real univ + entropy μ B Z (Y 0) :=
    (sub_le_self _ (potential_nonneg μ hB Z _)).trans
      (add_le_add (binary_bound μ _ _ (flag_size hB)) le_rfl)
  have h := Finset.sum_le_sum (s := Finset.range k) (fun i hi =>
    step μ hB (meas i (Finset.mem_range.mp hi)) (coarse i (Finset.mem_range.mp hi))
      (past i (Finset.mem_range.mp hi)) (fine i (Finset.mem_range.mp hi))
      (decoder i (Finset.mem_range.mp hi)) (pos i (Finset.mem_range.mp hi)))
  rw [Finset.sum_add_distrib] at h
  exact h.trans (add_le_add (a.le.trans b) le_rfl)

end CutOverlaps.Cells
