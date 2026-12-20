import ConditionalPowers.OriginalReturnGridRate
import ConditionalPowers.OriginalReturnGridLower

/-! Bounded entropy loss for the marginal systems, uniformly in the
time and in the number, positions and weights of the samples. The
exact-dimensional projection law is the external input at this step. -/

noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace ConditionalPowers.OriginalReturnInformation
open OriginalSourceFamilies OriginalReturnClass OriginalReturnWeights OriginalCanonicalCodes
open EntropyObservations EntropyFromLabels BlockGridGeometry GridJump FibreMeasure

def loss (J : Type) [Fintype J] (C U D R : ℝ) :=
  log (uncertainty J C U D + 1) + Fintype.card J + log ((2*R+3)^Fintype.card J)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Base F}
  {n m : ℕ} {C t D U : ℝ} {aux : Fin (n+1) → Block S}
  {x : Fin m → Space S} {w : Fin (n+m+1) → Block S}
  {V : Submodule ℝ (Space S)} {J : Type} [Fintype J]
  {Q : Space S →L[ℝ] (J → ℝ)}

  {d : ℝ} [DecidableEq J]

theorem sample_ceiling {R : ℝ} (hr : 0 ≤ R) (ht : 1 < t)
    {p : Fin m → ℝ} (hp : ∀ b, 0 < p b) (hs : ∑ b, p b = 1)
    (f : Fin m → J → EntropyLower.Grid (cap R t)) :
    (1/t) * ∑ j, sh (labelMass p f j) ≤
      Fintype.card J + log ((2*R+3)^Fintype.card J) := by
  have pos := zero_lt_one.trans ht
  have h0 (j) : 0 ≤ labelMass p f j := by
    exact Finset.sum_nonneg fun b _ => ite_nonneg (hp b).le le_rfl
  have card := floor_budget J hr pos.le
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at card
  have h := support_entropy _ h0 ((labelMass_total p f).trans hs)
    Finset.univ (by simp) (B := (2*R+3)^Fintype.card J * exp (Fintype.card J*t)) (by positivity) (by rw [Finset.card_univ]; exact card)
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at h
  have pos' : 0 ≤ log ((2*R+3)^Fintype.card J) :=
    log_nonneg (one_le_pow₀ (by linarith))
  rw [one_div,inv_mul_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_right ht.le pos']

theorem near_weighted (h : Dictionary S C t aux x w) (ht : 1 < t) (hc : 0 ≤ C)
    (q : Measure (Fin (n+m+1))) [IsProbabilityMeasure q]
    {p : Fin m → ℝ} (hp : ∀ b, 0 < p b)
    (hm : ∀ b, q {tags n m (.inr b)} = ENNReal.ofReal ((1-1/t)*p b))
    (inv : Preserved S V) (geom : QuotientBounds V Q U D)
    (ed : exactLocal ((stream q).map (Q ∘ address w)) d) :
    let H₀ := ∑ j, sh (labelMass p (grid Q (U*S.R) t ∘ x) j)
    (1-1/t)*H₀ - log (uncertainty J C U D + 1) ≤ (t+C)*d := by
  have mg := (Q.continuous.comp (address_continuous w)).measurable
  letI := Measure.isProbabilityMeasure_map (μ := stream q) mg.aemeasurable
  have hr := mul_nonneg ((norm_nonneg Q).trans geom.norm) S.R_nonneg
  have support : ∀ᵐ y ∂(stream q).map (Q ∘ address w), ‖y‖ ≤ U*S.R :=
    (ae_map_iff mg.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
      (Filter.Eventually.of_forall fun z => observed_bound geom (block_inside w (mem_range_self z)))
  apply upper_slope _ (add_pos_of_pos_of_nonneg (zero_lt_one.trans ht) hc) hr ed support
  intro L
  rw [entropy_map_observation _ _ _ mg (reading_measurable _ _)]
  exact lower h ht hc q hp hm inv geom L

theorem near (h : Dictionary S C t aux x w) (ht : 1 < t) (hc : 0 ≤ C)
    (q : Measure (Fin (n+m+1))) [IsProbabilityMeasure q]
    {p : Fin m → ℝ} (hp : ∀ b, 0 < p b) (hs : ∑ b, p b = 1)
    (hm : ∀ b, q {tags n m (.inr b)} = ENNReal.ofReal ((1-1/t)*p b))
    (inv : Preserved S V) (geom : QuotientBounds V Q U D)
    (ed : exactLocal ((stream q).map (Q ∘ address w)) d) :
    (∑ j, sh (labelMass p (grid Q (U*S.R) t ∘ x) j)) ≤
      (t+C)*d + loss J C U D (U*S.R) := by
  have hr := mul_nonneg ((norm_nonneg Q).trans geom.norm) S.R_nonneg
  have ha := near_weighted h ht hc q hp hm inv geom ed
  have hb := sample_ceiling hr ht hp hs (grid Q (U*S.R) t ∘ x)
  dsimp only at ha
  unfold loss
  linarith only [ha,hb]

end ConditionalPowers.OriginalReturnInformation
