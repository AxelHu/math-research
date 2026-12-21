import CurvedFibres.Trim

/-!
# Main factor at one resolution

One finite history is used per tested radius. A history comprises the
labels and the revealed special digits, so the count is for both together.
The source term is an ordinary spatial mass tail of the original law.
-/

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace CurvedFibres

variable {H A Y I : Type*} [MeasurableSpace H]

theorem rare_history (Λ : Measure H) (W : Finset I) (d : H → I)
    (hmem : ∀ h, d h ∈ W) (t : ℝ≥0∞) :
    Λ {h | Λ {k | d k = d h} < t} ≤ W.card * t := by
  classical
  let cell := fun w => {k | d k = w}
  let V := W.filter (fun w => Λ (cell w) < t)
  have hs : {h | Λ {k | d k = d h} < t} ⊆ ⋃ w ∈ V, cell w := by
    intro h hh
    exact mem_iUnion₂.mpr ⟨d h, Finset.mem_filter.mpr ⟨hmem h, hh⟩, rfl⟩
  calc
    _ ≤ Λ (⋃ w ∈ V, cell w) := measure_mono hs
    _ ≤ ∑ w ∈ V, Λ (cell w) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _w ∈ V, t := Finset.sum_le_sum fun _ hw => (Finset.mem_filter.mp hw).2.le
    _ ≤ W.card * t := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) _

namespace Split

variable [MeasurableSpace A] [NormedAddCommGroup Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]
  (D : Split H A Y) (Λ : Measure H) (P : Measure A)
  [IsProbabilityMeasure Λ] [IsProbabilityMeasure P]

/-- All scales are tested at the same random point. The simultaneous loss
is the source tail plus a sum of history-count times threshold. -/
theorem discarded_le (n : ℕ) (r : ℕ → ℝ) (b t : ℕ → ℝ≥0∞)
    (W : ℕ → Finset I) (d : ℕ → H → I) (m : ℕ → ℕ)
    (hmem : ∀ u ≤ n, ∀ h, d u h ∈ W u)
    (hd : ∀ u ≤ n, D.Matches (d u) (m u))
    (hr : ∀ u ≤ n, D.t ^ m u ≤ r u)
    (ht : ∀ u ≤ n, 0 < t u) :
    let μ := (Λ.prod P).map D.point
    (∫⁻ h, 1 - D.kept P n r b h univ ∂Λ) ≤
      μ {x | ∃ u ≤ n, t u * b u < μ (closedBall x (D.enlargement * r u))} +
        ∑ u ∈ Finset.range (n + 1), (W u).card * t u := by
  intro μ
  let A₀ := {x | ∃ u ≤ n, t u * b u < μ (closedBall x (D.enlargement * r u))}
  let rare := fun u => {h | Λ {k | d u k = d u h} < t u}
  let E := ⋃ u ∈ Finset.range (n + 1), rare u
  have hE : Λ E ≤ ∑ u ∈ Finset.range (n + 1), (W u).card * t u := by
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum ?_)
    intro u hu
    exact rare_history Λ (W u) (d u) (hmem u (Nat.le_of_lt_succ (Finset.mem_range.mp hu))) _
  rw [D.discarded_eq P Λ]
  have hsub : {z | (z.1, D.mainPoint z) ∉ D.good P n r b} ⊆
      D.point ⁻¹' A₀ ∪ (E ×ˢ (univ : Set A)) := by
    rintro ⟨h,a⟩ hbad
    by_contra hnot
    apply hbad
    intro u hu
    have hn : h ∉ E := fun he => hnot (Or.inr ⟨he, mem_univ _⟩)
    have hlo : t u ≤ Λ {k | d u k = d u h} := le_of_not_gt fun hlt =>
      hn (mem_iUnion₂.mpr ⟨u, Finset.mem_range.mpr (Nat.lt_succ_of_le hu), hlt⟩)
    have hup : μ (closedBall (D.point (h,a)) (D.enlargement * r u)) ≤ t u * b u :=
      le_of_not_gt fun hgt => hnot (Or.inl ⟨u, hu, hgt⟩)
    have hfin := lt_of_le_of_lt hlo (measure_lt_top Λ _)
    apply (ENNReal.mul_le_mul_iff_right (ht u hu).ne' hfin.ne).mp
    exact (mul_le_mul_left hlo _).trans
      ((D.history_ball Λ P (hd u hu) (hr u hu) h a).trans hup)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    (Measure.le_map_apply D.measurable_point.aemeasurable A₀) ?_))
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact hE

end Split

end CurvedFibres
