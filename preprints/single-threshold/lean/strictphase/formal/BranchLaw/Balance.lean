import BranchLaw.Heights
import BranchLaw.Density

/-! # From a sequence of finite laws to one transfer equation -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Profile

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {G : ℕ → X → ℝ≥0∞} {B : ℕ → Measure X}

structure Represents (ν : Measure X) (B : ℕ → Measure X) (G : ℕ → X → ℝ≥0∞) : Prop where
  meas : ∀ n, Measurable (G n)
  mono : Monotone G
  at_level : ∀ n, ν.withDensity (G n) = B n

lemma Represents.measurable (h : Represents ν B G) : Measurable (totalDensity G) :=
  Measurable.iSup h.meas

theorem Represents.limit (h : Represents ν B G) (E : Set X) (he : MeasurableSet E) :
    (ν.withDensity (totalDensity G)) E = ⨆ n, B n E := by
  rw [withDensity_apply _ he]
  unfold totalDensity
  rw [lintegral_iSup h.meas h.mono]
  exact iSup_congr fun n ↦ by rw [← withDensity_apply _ he,h.at_level]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {K : Set F}
    (vol : Measure F) [vol.IsAddHaarMeasure] {M : Measure F} {C : ℕ → Measure F}

theorem profile (h : Trace vol M K C) {D : ℝ≥0∞} (hD : D ≠ ∞)
    (hh : ∀ n, bill vol (C n) ≤ D * toll n) :
    Represents vol C (fun n ↦ density vol (C n)) ∧
      Layers vol M K (fun n ↦ density vol (C n)) := by
  haveI := h.finite
  have hc := from_bill vol h hD hh
  refine ⟨⟨hc.meas,hc.mono,fun n ↦ Slices.law vol _ (absolutely vol _ ?_)⟩,hc⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top) (hh n)

end Profile

section Balance

variable {S I X : Type*} [Fintype I] {P : Chain S I}
    {g : S → I → ℝ} {L U : ℝ} {s : S} {ρ : ℝ}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X}
    {d : Clock (P.lift g) Prod.snd} {B : ℕ → S × ℝ → Measure X}
variable (T : Trap (fun t : S × ℝ ↦ A t.1) K ρ)
    (R : Tower d A K B)
variable {ν : Measure X} [SigmaFinite ν] {G : S → ℕ → X → ℝ≥0∞}

include T R in
theorem balance (s : S) (e : I → X ≃ᵐ X) (J : I → ℝ)
    (he : ∀ i, ⇑(e i) = A s i)
    (hj : ∀ i, ν.map (e i) = ENNReal.ofReal (J i)⁻¹ • ν)
    (hg : Represents ν (fun n ↦ B n (s,0)) (G s))
    (hf : ∀ i, Represents ν (fun n ↦ B n (P.move s i,0)) (G (P.move s i))) :
    ∀ᵐ x ∂ν, totalDensity (G s) x =
      ∑ i, carried (P.p s i) (J i) (e i) (totalDensity (G (P.move s i))) x := by
  let f := fun i ↦ carried (P.p s i) (J i) (e i) (totalDensity (G (P.move s i)))
  have hm (i) : Measurable (f i) := carried_meas _ _ _ (hf i).measurable
  have hh : Measurable (fun x ↦ ∑ i, f i x) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ hm i)
  apply (withDensity_eq_iff_of_sigmaFinite hg.measurable.aemeasurable hh.aemeasurable).mp
  ext E hE
  rw [hg.limit _ hE,withDensity_apply _ hE,
    lintegral_finset_sum _ (fun i _ ↦ hm i)]
  refine (invariance T R s E hE).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← withDensity_apply (f i) hE]
  unfold f
  rw [substitute (P.nonneg _ _) (hj i) (hf i).measurable hE,
    (hf i).limit _ ((e i).measurable hE),he]
  rfl

end Balance

end BranchLaw
end
