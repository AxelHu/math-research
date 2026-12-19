import PeakCoeff.Link.PeakCount

/-! The cylinder estimate controls the genuine pushforward of the
initial probability under a prescribed word, without choosing a
probability space of infinite sequences. -/
noncomputable section
namespace PeakLink
open PeakBridge PeakFlat.DiscreteClockWords PeakFlat.RenewalWordSummability
  PeakFlat.ActualFourierLaw PeakFlat.LowPassSchwartz MeasureTheory
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def wordMap (L : I → V →L[ℝ] V) : List I → V →L[ℝ] V
  | [] => 1
  | i::w => wordMap L w * L i

namespace Presentation
variable {T : PeakSystem I V} (P : Presentation T G)

def product (w : List I) := (w.map P.gen).prod

theorem word_lift (w : List I) : P.Lift (P.product w) (wordMap T.L w) := by
  induction w with
  | nil => exact P.lift_one
  | cons i w ih => exact P.lift_mul (P.lift_gen i) ih

theorem word_time (w : List I) : P.C.time (P.product w)=wordDuration P.duration w := by
  induction w with
  | nil => exact P.C.time_one
  | cons i w ih =>
    change P.C.time (P.gen i*P.product w)=_
    rw [P.C.time_mul,ih,P.duration_eq,wordDuration,Nat.cast_add]

theorem word_ratio (w : List I) : P.S.scale (P.product w)=P.S.scale P.step^wordDuration P.duration w := by
  rw [← map_pow]
  exact P.scale_of_time ((P.word_time w).trans (P.time_step _).symm)

theorem word_gap {l : ℝ} (hl : 0<l) (b : ℝ) {η : ℝ} (hη : 0<η) (L : ℕ) :
    ∃ (N : ℕ) (δ : ℝ), 0<δ ∧ ∀ n B : ℕ, N ≤ B → B ≤ n →
      ∀ w : List I, wordDuration P.duration w ≤ n-B+L → ∀ x : V,
      l ≤ P.S.scale P.step^n*‖x‖ → P.S.scale P.step^n*‖x‖ ≤ b →
      (∀ v ∈ P.band l b, η ≤ P.S.scale P.step^(n-B)*‖x-P.center (P.step^n) v‖) →
      ‖T.F (wordMap T.L w x)‖ ≤ T.θ-δ := by
  obtain ⟨N,δ,hδ,h⟩ := P.overshoot_gap hl b hη L
  refine ⟨N,δ,hδ,fun n B hn hB w hw => h n B hn hB _ ?_ _ (P.word_lift w)⟩
  rw [P.word_time]
  exact_mod_cast hw

end Presentation

variable [MeasurableSpace V] [BorelSpace V]

def prefixLaw (ν : Measure V) (A : I → V →L[ℝ] V) (b : I → V) : List I → Measure V
  | [] => ν
  | i::w => (prefixLaw ν A b w).map (fun x => A i x + b i)

omit [FiniteDimensional ℝ V] [Fintype I] in
theorem prefix_probability (ν : Measure V) [IsProbabilityMeasure ν]
    (A : I → V →L[ℝ] V) (b : I → V) (w : List I) :
    IsProbabilityMeasure (prefixLaw ν A b w) := by
  induction w with
  | nil => exact ‹IsProbabilityMeasure ν›
  | cons i w ih =>
    letI : IsProbabilityMeasure (prefixLaw ν A b w) := ih
    exact Measure.isProbabilityMeasure_map ((A i).continuous.add continuous_const).aemeasurable

namespace Presentation
variable {T : PeakSystem I V} (P : Presentation T G)

theorem prefix_transform (ν : Measure V) [IsProbabilityMeasure ν]
    (A : I → V →L[ℝ] V) (b : I → V)
    (hF : T.F=fourier ν) (hA : ∀ i, T.L i=(A i).adjoint)
    (hc : ∀ i x, T.c i x=phase x (b i))
    (v : peakSpace T) (w : List I) (n : ℤ) (k : K P.C.time) :
    fourier (prefixLaw ν A b w) (P.freq v n k:V) =
      cylinder P.duration P.rot (P.value v) (P.edge v) w n k := by
  induction w generalizing n k with
  | nil =>
    simp only [prefixLaw,cylinder,wordDuration,wordState,wordPhase,Nat.cast_zero,sub_zero,
      one_mul,value,hF]
  | cons i w ih =>
    letI := prefix_probability ν A b w
    rw [prefixLaw,fourier_affine,← hA,P.shift,ih,cylinder_cons,edge,hc]

theorem prefix_bound [Fintype (K P.C.time)] (ν : Measure V) [IsProbabilityMeasure ν]
    (A : I → V →L[ℝ] V) (b : I → V)
    (hF : T.F=fourier ν) (hA : ∀ i, T.L i=(A i).adjoint)
    (hc : ∀ i x, T.c i x=phase x (b i))
    {v : peakSpace T} {i₀ : I}
    (H : Gauge P.duration P.rot (P.value v) (P.edge v) T.θ i₀)
    (w : List I) (n : ℕ) (k : K P.C.time) (hn : wordDuration P.duration w ≤ n) :
    let m := n-wordDuration P.duration w
    ‖fourier (prefixLaw ν A b w) (P.freq v n k:V)-(T.θ:ℂ)*H.u n k‖ ≤
      H.M*H.σ^(m/H.D)+T.θ*H.B*H.q^m := by
  rw [P.prefix_transform ν A b hF hA hc]
  exact H.cylinder_bound P.duration_pos (fun _ _ _ => T.char_unit _ _) T.θ_pos.le w n k hn

end Presentation
end PeakLink
