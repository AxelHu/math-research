import CutOverlaps.FractionVariance

/-! Stop at the first upward excursion of a conditional
fraction. Its price is paid from the remaining second moment. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Cells Ω} {U : Set Ω} {δ : ℝ}

def rising (μ : Measure Ω) (Y : ℕ → Cells Ω) (U : Set Ω) (δ : ℝ) (n k : ℕ) :=
  {x | ∃ i, n ≤ i ∧ i ≤ n+k ∧ fraction μ (Y n) U x + δ < fraction μ (Y i) U x}

omit [IsFiniteMeasure μ] in
theorem rising_event (inc : ∀ i j : ℕ, i ≤ j → (Y j).refines (Y i)) (n k : ℕ) :
    (Y (n+k)).Event (rising μ Y U δ n k) := by
  rintro x ⟨i,low,high,hit⟩ y hy
  refine ⟨i,low,high,?_⟩
  rwa [fraction_known μ (Y n) U x y (inc n _ (by omega) x hy),
    fraction_known μ (Y i) U x y (inc i _ high x hy)]

theorem rising_bound (inc : ∀ i j : ℕ, i ≤ j → (Y j).refines (Y i))
    (mU : MeasurableSet U) (hd : 0 < δ) (n k : ℕ) :
    μ.real (rising μ Y U δ n k) * δ^2 ≤
      ∫ x in rising μ Y U δ n k,
        (fraction μ (Y (n+k)) U x - fraction μ (Y n) U x)^2 ∂μ := by
  induction k with
  | zero =>
    have e : rising μ Y U δ n 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨i,h,g,b⟩
      rw [show i = n by omega] at b
      linarith only [hd,b]
    simp [e]
  | succ k ih =>
    let B := rising μ Y U δ n k
    let E := rising μ Y U δ n (k+1)
    let g := fun x =>
      (fraction μ (Y (n+(k+1))) U x - fraction μ (Y n) U x)^2
    have old : (Y (n+k)).Event B := rising_event inc _ _
    have e : MeasurableSet E := (rising_event inc n (k+1)).measurable
    have it : Integrable g μ :=
      ((fraction_known μ (Y (n+(k+1))) U).sub
        ((fraction_known μ (Y n) U).mono (inc _ _ (by omega)))).square.integrable μ
    have low : μ.real B * δ^2 ≤ ∫ x in B, g x ∂μ := by
      have grow := old.variance (μ := μ)
        ((fraction_known μ (Y n) U).mono (inc _ _ (by omega)))
        (inc _ (n+(k+1)) (by omega)) mU
      refine ih.trans ?_
      exact (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))).trans_eq grow.symm
    have fresh : μ.real (E \ B) * δ^2 ≤ ∫ x in E \ B, g x ∂μ := by
      rw [←smul_eq_mul,←setIntegral_const]
      refine setIntegral_mono_on (integrable_const _).integrableOn it.integrableOn
        (e.diff old.measurable) ?_
      rintro x ⟨⟨i,left,right,high⟩,miss⟩
      have eq : i = n+(k+1) := by
        by_contra h
        exact miss ⟨i,left,by omega,high⟩
      rw [eq] at high
      exact pow_le_pow_left₀ hd.le (by linarith only [high]) 2
    have dj : Disjoint (E \ B) B := disjoint_left.mpr fun _ h h' => h.2 h'
    have cover : E \ B ∪ B = E := by
      apply diff_union_of_subset
      rintro x ⟨i,lo,hi,good⟩
      exact ⟨i,lo,by omega,good⟩
    change μ.real E * δ^2 ≤ ∫ x in E, g x ∂μ
    rw [←cover,measureReal_union dj old.measurable,add_mul,
      setIntegral_union dj old.measurable it.integrableOn it.integrableOn]
    exact add_le_add fresh low

end CutOverlaps.Cells
