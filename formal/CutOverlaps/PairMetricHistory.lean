import CutOverlaps.PairMetricClock

/-! Recover every fixed history reading off one exceptional set.
The almost sure logarithmic slope is only used above a fixed
positive margin. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Phase

open Components Cells Information Angles
variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}

namespace ScaleData

variable (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

omit [Nonempty A] in
theorem readable {L : ℕ → ℕ} {a : ℝ} (above : d.χ < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n) (m : ℕ) (R : Cells X) :
    Readable p (fun n => s.coding.cell 0 (L n))
      ((Grid.past A m).pair ((s.observed d.meas).read R)) := by
  intro ε he
  let Y := s.observed d.meas
  obtain ⟨E,mE,price,r₀,pos,recover⟩ := trim_reading (p.law.map Y.value) R he
  let B := Y.value ⁻¹' E
  have mB : MeasurableSet B := mE.preimage Y.measurable
  have small : p.law.real Bᶜ ≤ ε := by
    unfold B
    rw [←preimage_compl,measureReal_def,←Measure.map_apply Y.measurable mE.compl]
    exact price
  obtain ⟨j,pay⟩ := (TestGeometry.mesh_eventually (a := 2*d.M) (half_pos pos)).exists
  let G := fun n i => {x : Path A | m ≤ i ∧ shift i x ∈ B ∧
    bits (d.scale i x) + j ≤ L n}
  refine ⟨B,mB,small,G,?_,?_⟩
  · intro n i _ x hx y hy
    have w : y ∈ (Grid.moved (Grid.past A i) i).atPoint x := by
      rw [Chunk.at_start]
      exact hy.2.2
    refine ⟨Grid.past_refines hx.1 (shift i x) w,?_⟩
    exact recover _ hx.2.1 _ hy.1.2.1
      (d.recover hx.2.2 (pay.trans_lt (half_lt_self pos)) hy.2.2 hy.2.1)
  obtain ⟨b,high,low⟩ := exists_between above
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((j:ℝ)/(a-b)))
  obtain ⟨N,all⟩ := eventually_atTop.1 fine
  filter_upwards [d.rate] with x hx
  filter_upwards [hx.eventually_lt_const high,big,eventually_ge_atTop N,eventually_ge_atTop m,
    eventually_gt_atTop 0] with i bound slack important read posI
  intro n hi hit
  refine ⟨read,hit,?_⟩
  have room := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (d.positive.trans above).le
  have short := (div_lt_iff₀ (Nat.cast_pos.mpr posI)).mp bound
  linarith only [short,(div_le_iff₀ (sub_pos.mpr low)).mp slack,room,all n (by omega)]

omit [Nonempty A] in
theorem conditional_upper {L : ℕ → ℕ} {a t : ℝ} (above : d.χ < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n)
    (gt : hiddenRate p (s.observed d.meas) < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, bill p (s.coding.cell 0 (L n)) n x ≤ n*t := by
  obtain ⟨m,near⟩ := exists_lt_of_ciInf_lt gt
  obtain ⟨R,h⟩ := (s.observed d.meas).near_cost p.law (words A 1) (Grid.past A m)
    (sub_pos.mpr near)
  exact (d.readable above fine m R).upper (h.trans_eq (add_sub_cancel _ _))

omit [CompactSpace X] in
theorem conditional_lower (L : ℕ → ℕ) {t : ℝ}
    (lt : t < hiddenRate p (s.observed d.meas)) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, n*t ≤ bill p (s.coding.cell 0 (L n)) n x := by
  choose R eq using fun n => s.grid_reading d.meas 0 (L n)
  have low := observed_lower s d.meas R p lt
  simp only [eq] at low
  exact low

omit [BorelSpace X] [Nonempty A] in
theorem rows {L : ℕ → ℕ} {a ε : ℝ} (below : a < d.χ)
    (coarse : ∀ᶠ n in atTop, (L n:ℝ) ≤ n*a) (he : 0 < ε) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop,
      score p.law univ (s.coding.cell 0 (L n)) (words A n) x ≤ n*ε := by
  obtain ⟨M,pos,short⟩ := s.prefix_rows
  obtain ⟨b,low,high⟩ := exists_between below
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (bits (1/(2*d.M))/(b-a)))
  apply rows_eventual (X := fun n => s.coding.cell 0 (L n))
    (B := fun n => {x | s.fast n (L n) x}) (fun n => short n (L n)) pos _ he
  filter_upwards [d.rate] with x hx
  filter_upwards [hx.eventually_const_lt high,coarse,large,eventually_gt_atTop 0]
    with n speed up enough hn
  apply d.fast
  have fast := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp speed
  linarith only [fast,up,(div_le_iff₀ (sub_pos.mpr low)).mp enough]

end ScaleData
end CutOverlaps.Phase
