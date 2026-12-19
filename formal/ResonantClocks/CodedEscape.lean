import SimilarityDimension.Avoidance
import SimilarityDimension.Stationary
import DiagonalDimension.EvolutionLimit

/-! Infinite coding and affine anti-concentration for a full similarity
system. The finite probe estimate comes from ExactOverlaps. -/
noncomputable section
namespace ResonantClocks.CodedEscape
open MeasureTheory Filter Topology Real
open SimilarityDimension SimilarityDimension.SIFS PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension
open scoped ENNReal

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (D : SIFS A E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_code (ω : ℕ → A) : ‖D.code ω‖ ≤ D.radius := by
  exact le_of_tendsto (D.code_limit ω).norm (Eventually.of_forall fun _ => D.Bcap _)

theorem code_cap {S : Set E} (hs : MeasurableSet S)
    {n : ℕ} (g : W A n → ℝ) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1)
    (h : ∀ ω, D.code ω ∈ S → g (initial n ω) = 1) :
    D.measure.real S ≤ mean (D.law n) g := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have he : D.measure.real S = (DiagonalDimension.letters D.μ).real (D.code ⁻¹' S) := by
    exact congrArg ENNReal.toReal (Measure.map_apply (μ := DiagonalDimension.letters D.μ) D.code_meas hs)
  rw [he,← integral_indicator_one (D.code_meas hs)]
  change _ ≤ mean (words D.μ n) g
  rw [← initial_integral]
  apply integral_mono ((integrable_const _).indicator (D.code_meas hs))
  · refine Integrable.of_bound
      (((measurable_of_finite g).comp (initial_meas n)).aestronglyMeasurable) 1 ?_
    exact ae_of_all _ fun ω => by rw [norm_of_nonneg (hg _)]; exact hg' _
  intro ω
  by_cases hω : D.code ω ∈ S
  · rw [Set.indicator_of_mem (show ω ∈ D.code ⁻¹' S from hω)]
    exact (h ω hω).ge
  · rw [Set.indicator_of_notMem (show ω ∉ D.code ⁻¹' S from hω)]
    exact hg _

theorem word_cap {S : Set E} (hs : MeasurableSet S) {B : ℝ} (n : ℕ)
    (h : ∀ w : W A n, D.measure.real (D.F w ⁻¹' S) ≤ B) :
    D.measure.real S ≤ B := by
  induction n generalizing S with
  | zero =>
    have he : D.F (fun i : Fin 0 => Fin.elim0 i) = id := by
      funext x
      simp [SIFS.F,SIFS.B,SIFS.O,SIFS.L,SIFS.rat,SIFS.trn,SIFS.rot,SIFS.one_apply]
    simpa [he] using h (fun i => Fin.elim0 i)
  | succ n ih =>
    have hh (a : A) : D.measure.real (D.letter a ⁻¹' S) ≤ B := by
      apply ih ((D.letter_continuous a).measurable hs)
      intro w
      have he : D.F w ⁻¹' (D.letter a ⁻¹' S) = D.F (prepend a w) ⁻¹' S := by
        ext x
        simp [D.actWord_lead]
      rw [he]
      exact h _
    have he : D.measure.real S =
        mean D.μ (fun a => D.measure.real (D.letter a ⁻¹' S)) := by
      conv => lhs; rw [Measure.real_def,D.fixed_point]
      rw [Measure.sum_apply _ hs,tsum_fintype,
        ENNReal.toReal_sum]
      · apply Finset.sum_congr rfl
        intro a _
        rw [Measure.smul_apply,Measure.map_apply (D.letter_continuous a).measurable hs,
          smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (D.pos a).le]
        rfl
      · exact fun a _ => by
          rw [Measure.smul_apply,smul_eq_mul]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [he]
    exact (mean_mono D.μ hh).trans_eq (mean_const D.μ B)

theorem infinite_avoidance (hf : D.Full) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (S : Set E), MeasurableSet S → ∀ p : Param E, 0 < ‖p‖ →
      (∀ ω, D.code ω ∈ S → ‖evalAt (D.code ω) p‖ ≤ exp (-(τ*t)) / 2 * ‖p‖) →
      D.measure.real S ≤ exp (-(c*t)) := by
  obtain ⟨c,K,hc,_,h⟩ := D.avoids hf hτ
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with t ht
  intro S hs p hp hh
  have lim := D.shrink_zero.mul_const (D.radius : ℝ)
  rw [zero_mul] at lim
  obtain ⟨m,hm,he⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K*t))).and
    (lim.eventually_lt_const (show 0 < exp (-(τ*t))/2 by positivity))).exists
  apply le_trans _ (ht m hm p)
  refine code_cap D hs _ (fun _ => mark_nn _) (fun _ => mark_le _) ?_
  intro ω hω
  apply mark_true
  let w := initial m ω
  have hd : ‖D.B w - D.code ω‖ < exp (-(τ*t))/2 := by
    rw [norm_sub_rev]
    exact ((D.code_tube ω m).trans
      (mul_le_mul_of_nonneg_right (D.shrink _) (Nat.cast_nonneg _))).trans_lt he
  have hb : ‖evalAt (D.B w) p - evalAt (D.code ω) p‖ < ‖p‖ * (exp (-(τ*t))/2) := by
    rw [evalAt,evalAt,add_sub_add_left_eq_sub,← map_sub]
    exact (p.2.le_opNorm _).trans_lt
      (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (norm_snd_le p) hd (norm_nonneg _) hp)
  have hl := norm_le_norm_sub_add (evalAt (D.B w) p) (evalAt (D.code ω) p)
  change ‖evalAt (D.B w) p‖ < _
  linarith only [hb,hl,hh ω hω]

end ResonantClocks.CodedEscape
