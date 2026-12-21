import ConditionalPowers.OriginalParameterWindows
import MovingExceptions.TubeIncidence

/-! Independent cross-paper use of the parameter law. Every selected
cell admits the adaptive incidence bound before letters, rows, or
their strip witnesses are chosen. -/
noncomputable section
open MeasureTheory Set Metric Module
open scoped ENNReal
namespace MovingLinks.ParameterWindows
open ConditionalPowers ConditionalPowers.TubeGridLabels ConditionalPowers.WindowLayer
  ConditionalPowers.WindowIteration ConditionalPowers.WindowBudget
open MovingExceptions MovingExceptions.Strips

variable {b d : ℕ} {M η : ℝ}

theorem from_layer {a : Layer b} (ha : valid a (b-d) M η)
    (hM : 0 < M) {k : Key b} (hk : k ∈ a.keys) :
    a.law k univ ≤ 1 ∧ Flat (a.law k) d (M^2)⁻¹ (M^(-η)) := by
  obtain ⟨_,hl,_,hf⟩ := ha k hk
  refine ⟨hl,fun A hn hd => ?_⟩
  have hr : finrank ℝ A.direction = b - d := by simpa [E] using hd
  have hA := hf ⟨A,hn,hr⟩
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hA).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hM.le _))

def CellIncidence (ν : Measure (E b)) (d : ℕ) (M η : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → ℝ) (S : ι → Set (E b)) (a B p r ε : ℝ)
      (m : ℕ), (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ 1 →
    (∀ i, MeasurableSet (S i)) → 0 ≤ a → (∀ i, a ≤ ν.real (S i)) →
    0 < p → 0 ≤ B → d * (B*(M^2)⁻¹ + r) < (m:ℝ) * (p*(M^2)⁻¹) → 0 ≤ ε →
    (∀ n < d, ∀ J : Submodule ℝ (E b), finrank ℝ J = b - n →
      ∑ i, w i * miss (Pivot (S i) B p r J) ≤ ε) →
    (a * ∑ i, w i)^d ≤ (m:ℝ)^d * M^(-η) + d * ε

theorem from_frostman (hd : 1 ≤ d) (hdb : d ≤ b)
    (μ : Measure (E b)) [IsProbabilityMeasure μ] (z : E b) (R : ℝ) (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, x ∈ closedBall z R)
    (C γ η : ℝ) (hη : 0 < η) (hηγ : η < γ/2)
    (hF : ∀ x r, 0 < r → r ≤ 1 → μ.real (ball x r) ≤ C*r^(((b-d:ℕ):ℝ)+γ)) :
    ∃ (L : ℕ) (c K : ℝ), 0<L ∧ 0<c ∧ 0≤K ∧ ∀ M : ℝ, 2 ≤ M →
      ∃ (a : ℕ → Layer b) (D : Set (E b)), MeasurableSet D ∧
        (∀ i < L, valid (a i) (b-d) (scale M i) η ∧ ∀ k ∈ (a i).keys,
          CellIncidence ((a i).law k) d (scale M i) η) ∧
        (∑ i ∈ Finset.range L, weight (a i)) ≤ (L:ℝ≥0∞) ∧
        μ = (∑ i ∈ Finset.range L, total (a i)) + μ.restrict D ∧
        μ.real D ≤ K * M^(-c) := by
  obtain ⟨L,c,K,hL,hc,hK,h⟩ :=
    OriginalParameterWindows.decompose hd hdb μ z R hR hsupp C γ η hη hηγ hF
  refine ⟨L,c,K,hL,hc,hK,fun M hM => ?_⟩
  obtain ⟨a,D,hD,ha,hw,heq,hres⟩ := h M hM
  refine ⟨a,D,hD,fun i hi => ⟨ha i hi,fun k hk => ?_⟩,hw,heq,hres⟩
  have hm : 0 < scale M i := zero_lt_one.trans_le (scale_ge_one (by linarith) i)
  obtain ⟨hu,hflat⟩ := from_layer (ha i hi) hm hk
  let ν := (a i).law k
  haveI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hu ENNReal.one_lt_top⟩
  have hν : ν.real univ ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hu
  intro ι _ w S u B p r ε m hpos hs hS hu' hth hp hB hmb hε hbad
  apply Strips.incidence hd hν w hpos hs hS hu' hth hp (by positivity) hB hmb
    (Real.rpow_nonneg hm.le _) hε hflat
  intro n hn J hj
  exact hbad n hn J (by simpa [E] using hj)

#print axioms from_frostman
end MovingLinks.ParameterWindows
