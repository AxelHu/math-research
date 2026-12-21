import CutOverlaps.Drift
import CutOverlaps.ScoreChain

/-! Almost sure strict slope bounds. All time indices start at
zero, in agreement with the letter and grid observations. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Drift

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {f : X → ℝ} {a C : ℝ}

theorem point_upper (h : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) (above : (∫ x, f x ∂μ) < a) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, total T f n x ≤ n*a := by
  obtain ⟨b,low,high⟩ := exists_between above
  have negligible : ∀ᵐ x ∂μ, x ∉ ⋂ k, excess T f b k := by
    simpa only [ae_iff,not_not,setOf_mem_eq] using null h mf it nn low
  filter_upwards [negligible] with x hx
  obtain ⟨k,bounded⟩ := not_forall.mp (mt mem_iInter.mpr hx)
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((k:ℝ)/(a-b)))
  filter_upwards [large] with n hn
  have q : total T f n x ≤ k+n*b := le_of_not_gt fun hit => bounded ⟨n,hit⟩
  linarith only [q,(div_le_iff₀ (sub_pos.mpr high)).mp hn]

theorem point_lower (h : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (cap : ∀ x, f x ≤ C) (below : a < ∫ x, f x ∂μ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, n*a ≤ total T f n x := by
  have cmp : (∫ x, C - f x ∂μ) < C-a := by
    rw [integral_sub (integrable_const _) it,integral_const,probReal_univ,one_smul]
    exact sub_lt_sub_left below _
  filter_upwards [point_upper h (measurable_const.sub mf)
    ((integrable_const C).sub it) (fun x => sub_nonneg.mpr (cap x)) cmp] with x hx
  filter_upwards [hx] with n hn
  simp only [total,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hn
  unfold total
  linarith only [hn]

theorem path_total {A : Type*} (f : Path A → ℝ) (x : Path A) (n : ℕ) :
    total (shift 1) f n x = ∑ i ∈ Finset.range n, f (shift i x) := by
  simp only [total,shift_iterate,mul_one]

end CutOverlaps.Drift
