import Recovery.Application

/-! # A test for positivity along arbitrary sequences of shrinking balls -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section PositiveVolume

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [ν.IsAddHaarMeasure]
    {E K : Set F} {x : F}

def Shares (ν : Measure F) (E : Set F) (x : F) :=
  ∃ c : ℝ≥0∞, 0 < c ∧ ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧
    ∀ n, c ≤ ν (E ∩ closedBall x (r n)) / ν (closedBall x (r n))

theorem density_test (he : MeasurableSet E) (hk : ∀ x ∈ K, Shares ν E x) :
    ∀ᵐ x ∂ν, x ∈ K → x ∈ E := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet ν he]
    with x hx
  intro h
  obtain ⟨c,hc,r,hr,hs⟩ := hk x h
  by_contra hn
  rw [indicator_of_notMem hn] at hx
  exact hc.not_ge (ge_of_tendsto (hx.comp hr) (Eventually.of_forall hs))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] [ν.IsAddHaarMeasure] in
lemma subset_preimage (e : F ≃ᵐ F) {a : ℝ} (ha : 0 < a)
    (hd : ν.map e = ENNReal.ofReal a⁻¹ • ν)
    {B : Set F} (he : ∀ᵐ y ∂ν, y ∈ B → e y ∈ E) :
    ENNReal.ofReal a * ν B ≤ ν E := by
  have hh := measure_mono_ae (show B ≤ᵐ[ν] e ⁻¹' E from he)
  rw [← e.map_apply,hd,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_inv_of_pos ha] at hh
  have hn := (ENNReal.ofReal_pos.mpr ha).ne'
  exact (mul_le_mul_right hh (ENNReal.ofReal a)).trans_eq
    (ENNReal.mul_inv_cancel_left hn ENNReal.ofReal_ne_top)

end PositiveVolume

section DensityRatio

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [ν.IsAddHaarMeasure]
    {E K : Set F} {x : F}

lemma portion {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (e : F ≃ᵐ F)
    (hd : ν.map e = ENNReal.ofReal a⁻¹ • ν)
    {B : Set F} (he : ∀ᵐ y ∂ν, y ∈ B → e y ∈ E)
    (hb : ∀ y ∈ B, dist (e y) x ≤ r)
    {δ : ℝ≥0∞} (hp : δ * ENNReal.ofReal (r ^ Module.finrank ℝ F) ≤ ENNReal.ofReal a * ν B) :
    δ / ν (ball 0 1) ≤ ν (E ∩ closedBall x r) / ν (closedBall x r) := by
  have hn := (ν.measure_pos_of_mem_nhds (closedBall_mem_nhds x hr)).ne'
  apply (ENNReal.le_div_iff_mul_le (.inl hn) (.inl measure_closedBall_lt_top.ne)).mpr
  have hh : ∀ᵐ y ∂ν, y ∈ B → e y ∈ E ∩ closedBall x r := by
    filter_upwards [he] with y hy
    exact fun h ↦ ⟨hy h,hb y h⟩
  apply le_trans _ (subset_preimage e ha hd hh)
  rw [ν.addHaar_closedBall x hr.le,mul_comm _ (ν (ball 0 1)),← mul_assoc,
    ENNReal.div_mul_cancel (ν.measure_pos_of_mem_nhds (ball_mem_nhds 0 one_pos)).ne' measure_ball_lt_top.ne]
  exact hp

lemma share_from {δ : ℝ≥0∞} (hd : 0 < δ)
    {r a : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    (hr' : ∀ n, 0 < r n) (ha : ∀ n, 0 < a n) (e : ℕ → F ≃ᵐ F)
    (hm : ∀ n, ν.map (e n) = ENNReal.ofReal (a n)⁻¹ • ν)
    (B : ℕ → Set F) (he : ∀ n, ∀ᵐ y ∂ν, y ∈ B n → e n y ∈ E)
    (hb : ∀ n, ∀ y ∈ B n, dist (e n y) x ≤ r n)
    (hp : ∀ n, δ * ENNReal.ofReal (r n ^ Module.finrank ℝ F) ≤ ENNReal.ofReal (a n) * ν (B n)) :
    Shares ν E x :=
  ⟨δ / ν (ball 0 1),ENNReal.div_pos hd.ne' measure_ball_lt_top.ne,r,hr,
    fun n ↦ portion (hr' n) (ha n) (e n) (hm n) (he n) (hb n) (hp n)⟩

end DensityRatio

end BranchLaw
end
