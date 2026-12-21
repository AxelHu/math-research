import CurvedFibres.History

/-!
# Selecting the main points measurably

The screening rule inspects the untrimmed law at the main point.
Its cost is computed under the original product law. There is no
environment-wise bound on the fraction discarded.
-/

open MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal

noncomputable section

namespace CurvedFibres.Split

variable {H A Y : Type*} [MeasurableSpace H] [MeasurableSpace A]
  [NormedAddCommGroup Y] [MeasurableSpace Y]
  (D : Split H A Y) (P : Measure A)

def good (n : ℕ) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞) : Set (H × Y) :=
  {z | ∀ u ≤ n, D.mainLaw P z.1 (closedBall z.2 (r u)) ≤ b u}

def kept (n : ℕ) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞) (h : H) : Measure Y :=
  (D.mainLaw P h).restrict (Prod.mk h ⁻¹' D.good P n r b)

theorem kept_le (n : ℕ) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞) (h : H) :
    D.kept P n r b h ≤ D.mainLaw P h := Measure.restrict_le_self

variable [BorelSpace Y]

/-- Arbitrary centres are allowed, at half the tested radius. -/
theorem kept_ball (n : ℕ) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞) (h : H)
    {u : ℕ} (hu : u ≤ n) (y : Y) {s : ℝ} (hs : s + s ≤ r u) :
    D.kept P n r b h (closedBall y s) ≤ b u := by
  rw [kept, Measure.restrict_apply measurableSet_closedBall]
  rcases Set.eq_empty_or_nonempty (closedBall y s ∩ Prod.mk h ⁻¹' D.good P n r b) with he | he
  · rw [he, measure_empty]
    exact zero_le _
  obtain ⟨x, hx, hg⟩ := he
  have htest : D.mainLaw P h (closedBall x (r u)) ≤ b u := hg u hu
  refine (measure_mono ?_).trans htest
  intro z hz
  have h₁ := mem_closedBall.mp hz.1
  have h₂ := mem_closedBall.mp hx
  exact mem_closedBall.mpr ((dist_triangle z y x).trans
    ((add_le_add h₁ ((dist_comm y x).le.trans h₂)).trans hs))

variable [CompleteSpace Y] [SecondCountableTopology Y]

theorem measurable_good [SFinite P] (n : ℕ) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞) :
    MeasurableSet (D.good P n r b) := by
  unfold good
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => ?_
  let E : Set ((H × Y) × A) :=
    {v | dist (D.mainPoint (v.1.1, v.2)) v.1.2 ≤ r u}
  have he : MeasurableSet E := measurableSet_le
    ((D.measurable_mainPoint.comp (measurable_fst.fst.prodMk measurable_snd)).dist
      measurable_fst.snd) measurable_const
  have heq : (fun z : H × Y => D.mainLaw P z.1 (closedBall z.2 (r u))) =
      fun z : H × Y => P (Prod.mk z ⁻¹' E) := by
    funext z
    have hm : Measurable fun a => D.mainPoint (z.1, a) :=
      D.measurable_mainPoint.comp measurable_prodMk_left
    rw [mainLaw, Measure.map_apply hm measurableSet_closedBall]
    rfl
  have hm : Measurable fun z : H × Y => D.mainLaw P z.1 (closedBall z.2 (r u)) := by
    rw [heq]
    exact measurable_measure_prodMk_left he
  exact measurableSet_le hm measurable_const

/-- The retained measures form a measurable family. -/
theorem measurable_kept [SFinite P] (n : ℕ) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞) :
    Measurable (D.kept P n r b) := by
  apply Measure.measurable_of_measurable_coe
  intro V hV
  let S := {z : H × A | D.mainPoint z ∈ V ∧ (z.1, D.mainPoint z) ∈ D.good P n r b}
  have hS : MeasurableSet S :=
    (D.measurable_mainPoint hV).inter
      ((measurable_fst.prodMk D.measurable_mainPoint) (D.measurable_good P n r b))
  have heq : (fun h => D.kept P n r b h V) = fun h => P (Prod.mk h ⁻¹' S) := by
    funext h
    have hm : Measurable fun a => D.mainPoint (h, a) :=
      D.measurable_mainPoint.comp measurable_prodMk_left
    rw [kept, Measure.restrict_apply hV, mainLaw, Measure.map_apply hm
      (hV.inter (measurable_prodMk_left (D.measurable_good P n r b)))]
    rfl
  rw [heq]
  exact measurable_measure_prodMk_left hS

omit [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] in
/-- The selection is a function of the main law alone. -/
theorem kept_eq (n : ℕ) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞) (h k : H)
    (he : D.mainLaw P h = D.mainLaw P k) : D.kept P n r b h = D.kept P n r b k := by
  have hs : Prod.mk h ⁻¹' D.good P n r b = Prod.mk k ⁻¹' D.good P n r b := by
    ext x
    simp only [mem_preimage, good, mem_setOf_eq, he]
  rw [kept, kept, he, hs]

/-- Exact averaging of the discarded mass, before any union bound. -/
theorem discarded_eq [IsProbabilityMeasure P] (Λ : Measure H)
    (n : ℕ) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞) :
    (∫⁻ h, 1 - D.kept P n r b h univ ∂Λ) =
      Λ.prod P {z | (z.1, D.mainPoint z) ∉ D.good P n r b} := by
  let B : Set (H × A) := {z | (z.1, D.mainPoint z) ∉ D.good P n r b}
  have hB : MeasurableSet B :=
    (measurable_fst.prodMk D.measurable_mainPoint) (D.measurable_good P n r b).compl
  rw [Measure.prod_apply hB]
  apply lintegral_congr
  intro h
  have hm : Measurable fun a => D.mainPoint (h, a) :=
    D.measurable_mainPoint.comp measurable_prodMk_left
  let U := Prod.mk h ⁻¹' D.good P n r b
  have hU : MeasurableSet U := measurable_prodMk_left (D.measurable_good P n r b)
  rw [kept, Measure.restrict_apply_univ, mainLaw, Measure.map_apply hm hU]
  have he := measure_compl (μ := P) (hm hU) (measure_ne_top P _)
  rw [measure_univ] at he
  exact he.symm

end CurvedFibres.Split
