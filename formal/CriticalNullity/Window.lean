import CriticalNullity.Cover

/-! Cover estimates from fixed-length exponential moments. Nothing is
assumed about doubling or the dimension of the metric space. -/

open Finset Filter MeasureTheory Metric
noncomputable section

namespace CriticalNullity

def window (a : ℕ → ℝ) (n L : ℕ) := ∑ i ∈ range L, a (n + i)

/-- The threshold for n can depend on L. The bound K cannot. -/
def LateBound (a : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ L, ∀ᶠ n in atTop, window a n L ≤ K

section Probability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

def charges (d w : ℕ → ℝ) (n L : ℕ) (x : X) : ℝ :=
  ∑ i ∈ range L, w (n + i) * μ.real (closedBall x (d (n + i)))

variable {d w : ℕ → ℝ} {N : ℕ → ℕ}

theorem cover_cost (P : ∀ i, Cover X (d i) (N i)) (hw : ∀ i, 0 ≤ w i)
    (hN : ∀ i, 0 < N i) (n L : ℕ) (c : ℝ) (hc : 0 < c)
    (hI : Integrable (fun x => Real.exp (c * charges μ d w n L x)) μ) :
    c * window (fun i => w i / N i) n L + 1 ≤
      ∫ x, Real.exp (c * charges μ d w n L x) ∂μ := by
  let g (i : ℕ) (x : X) := w i * (P i).hit μ x
  have hi (i : ℕ) : Integrable (g i) μ := ((P i).hit_integrable μ).const_mul _
  have lower (i : ℕ) : w i / N i ≤ ∫ x, g i x ∂μ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hN i))]
    unfold g
    rw [integral_const_mul, mul_assoc, mul_comm _ (N i : ℝ)]
    exact le_mul_of_one_le_right (hw i) ((P i).collision_lower μ)
  let G (x : X) := ∑ i ∈ range L, g (n + i) x
  have hG : Integrable G μ := integrable_finset_sum _ fun i _ => hi (n + i)
  have hsum : window (fun i => w i / N i) n L ≤ ∫ x, G x ∂μ := by
    unfold G window
    rw [integral_finset_sum _ (fun i _ => hi (n + i))]
    exact sum_le_sum fun i _ => lower _
  have hcomp (x : X) : G x ≤ charges μ d w n L x :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((P _).hit_le μ x) (hw _)
  calc
    _ ≤ c * (∫ x, G x ∂μ) + 1 := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hsum hc.le) _
    _ = ∫ x, (c * G x + 1) ∂μ := by
      rw [integral_add (hG.const_mul c) (integrable_const (1 : ℝ)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ _ := integral_mono ((hG.const_mul c).add (integrable_const _)) hI fun x =>
      le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (hcomp x) hc.le) _)
        (Real.add_one_le_exp _)

theorem from_exponential (P : ∀ i, Cover X (d i) (N i)) (hw : ∀ i, 0 ≤ w i)
    (hN : ∀ i, 0 < N i) {c K : ℝ} (hc : 0 < c)
    (h : ∀ L, ∀ᶠ n in atTop,
      Integrable (fun x => Real.exp (c * charges μ d w n L x)) μ ∧
      (∫ x, Real.exp (c * charges μ d w n L x) ∂μ) ≤ K) :
    LateBound (fun i => w i / N i) ((K - 1) / c) := by
  intro L
  filter_upwards [h L] with n hn
  rw [le_div_iff₀ hc, mul_comm, le_sub_iff_add_le]
  exact (cover_cost μ P hw hN n L c hc hn.1).trans hn.2

end Probability

namespace LateBound

variable {a : ℕ → ℝ} {K : ℝ}

lemma limsup (h : LateBound a K) (ha : ∀ i, 0 ≤ a i) (L : ℕ) :
    Filter.limsup (fun n => window a n L) atTop ≤ K := by
  have hl : ∀ᶠ n in atTop, 0 ≤ window a n L :=
    Eventually.of_forall fun _ => sum_nonneg fun _ _ => ha _
  exact limsup_le_of_le (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le (h L)

/-- Even repeated prefixes of a single pattern are excluded if its
reciprocal covering costs are not summable. Offsets can have cost zero. -/
theorem pattern (h : LateBound a K) {b : ℕ → ℝ}
    (rep : ∀ L, ∃ᶠ n in atTop, ∀ i < L, b i ≤ a (n + i)) (L : ℕ) :
    ∑ i ∈ range L, b i ≤ K := by
  obtain ⟨n, hn, hk⟩ := ((rep L).and_eventually (h L)).exists
  exact (sum_le_sum fun i hi => hn i (mem_range.mp hi)).trans hk

end LateBound

end CriticalNullity
