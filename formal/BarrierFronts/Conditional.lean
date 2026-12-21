import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Amplifying a uniform one-particle comparison

The number of trials may depend on the history. The result applies
to a finite conditional product for each history separately.
-/

namespace BarrierFronts

open MeasureTheory Set Filter Topology

noncomputable section

def success {ι : Type*} (s : Finset ι) (p : ι → ℝ) :=
  1 - ∏ i ∈ s, (1 - p i)

theorem success_nonneg {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) : 0 ≤ success s p := by
  apply sub_nonneg.mpr
  apply Finset.prod_le_one
  · exact fun i _ ↦ sub_nonneg.mpr (hp i).2
  · exact fun i _ ↦ sub_le_self _ (hp i).1

theorem success_scale {ι : Type*} (s : Finset ι) {p q : ι → ℝ} {c : ℝ}
    (hc : c ∈ Icc (0:ℝ) 1) (hp : ∀ i, p i ∈ Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) (h : ∀ i, c * p i ≤ q i) :
    c * success s p ≤ success s q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [success]
  | @insert i s hi ih =>
    have hs := success_nonneg s hp
    have hb : success s p ≤ 1 :=
      sub_le_self _ (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hp j).2)
    have he (f : ι → ℝ) : success (insert i s) f =
        f i + (1-f i) * success s f := by
      rw [success,Finset.prod_insert hi,success]
      ring
    rw [he,he]
    calc
      _ ≤ c*p i + (1-c*p i)*(c*success s p) := by
        linarith only [mul_nonneg (sub_nonneg.mpr hc.2)
          (mul_nonneg (mul_nonneg hc.1 (hp i).1) hs)]
      _ ≤ q i + (1-q i)*(c*success s p) := by
        have h' := mul_le_one₀ hc.2 hs hb
        linarith only [mul_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr h')]
      _ ≤ _ := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hq i).2)) _

/-- A lower bound for the probability of producing enough descendants,
and an upper bound for survival under the more restrictive barrier. -/
def Trials (c p q : ℝ) : Prop :=
  ∃ (m : ℕ) (s g : Fin m → ℝ),
    (∀ i, s i ∈ Icc (0:ℝ) 1) ∧ (∀ i, g i ∈ Icc (0:ℝ) 1) ∧
    (∀ i, c * s i ≤ g i) ∧ p ≤ success Finset.univ s ∧ success Finset.univ g ≤ q

theorem Trials.bound {c p q : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (h : Trials c p q) :
    c*p ≤ q := by
  obtain ⟨m,s,g,hs,hg,he,hp,hq⟩ := h
  exact (mul_le_mul_of_nonneg_left hp hc.1).trans ((success_scale _ hc hs hg he).trans hq)

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def probabilityGiven (μ : Measure Ω) (ℱ : Filtration ℕ m) (S : Set Ω) (n : ℕ) :=
  μ[S.indicator (fun _ ↦ (1:ℝ)) | ℱ n]

theorem event_limit (ℱ : Filtration ℕ m) (hℱ : (⨆ n, ℱ n) = m)
    {S : Set Ω} (hs : MeasurableSet S) :
    ∀ᵐ z ∂μ, Tendsto (fun n ↦ probabilityGiven μ ℱ S n z) atTop
      (𝓝 (S.indicator (fun _ ↦ (1:ℝ)) z)) := by
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hs
  apply hi.tendsto_ae_condExp
  rw [hℱ]
  exact stronglyMeasurable_const.indicator hs

theorem conditional_inclusion (ℱ : Filtration ℕ m) (hℱ : (⨆ n, ℱ n) = m)
    {S G : Set Ω} (hs : MeasurableSet S) (hg : MeasurableSet G)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (h : ∀ᶠ n in atTop, ∀ᵐ z ∂μ,
      Trials c (probabilityGiven μ ℱ S n z) (probabilityGiven μ ℱ G n z)) :
    ∀ᵐ z ∂μ, z ∈ S → z ∈ G := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have hall : ∀ᵐ z ∂μ, ∀ n, k ≤ n →
      Trials c (probabilityGiven μ ℱ S n z) (probabilityGiven μ ℱ G n z) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : k ≤ n
    · exact (hk n hn).mono fun _ hh _ ↦ hh
    · exact Eventually.of_forall fun _ hnk ↦ (hn hnk).elim
  filter_upwards [hall,event_limit ℱ hℱ hs,event_limit ℱ hℱ hg] with z hz hS hG
  have he := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := c)).mul hS) hG
    ((eventually_ge_atTop k).mono fun n hn ↦ (hz n hn).bound ⟨hc.le,hc'⟩)
  intro hzS
  by_contra hzG
  rw [indicator_of_mem hzS,indicator_of_notMem hzG,mul_one] at he
  exact hc.not_ge he

end

end BarrierFronts
