import SliceWindows.Criterion
import SliceWindows.Posterior

/-!
# Observable posteriors and one-observation moments

This interface replaces the two information tails and the scalar count
by conditional integral identities and the exponential moments supplied
by counting available observations.  For information in bits use log 2
as the positive exponential scale.
-/

open Finset Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace SliceWindows

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Ω → Readout} {t β ε a C τ : ℝ} {b : ℕ → ℕ}

def childInfo (x : Readout) (i l n : ℕ) : ℝ :=
  segment (x.post (i+l+n)) i l

/-- A jump read from a posterior process, conditional on the true child.
The initial sigma-algebra already includes the coarse projection. -/
def ObservedJump (μ : Measure Ω) (X : Ω → Readout) (τ : ℝ) (i l : ℕ) : Prop :=
  ∃ (A : ℕ → Set Ω) (q : ℕ → ℕ → Ω → ℝ)
    (F : ℕ → MeasurableSpace Ω) (s : Finset ℕ),
    PosteriorFamily μ A q F s ∧
    ∀ᵐ z ∂μ, IsLUB (Set.range fun n => childInfo (X z) i l n - childInfo (X z) i l 0)
      ((X z).jump i l) ∧
      ∃ j ∈ s, z ∈ A j ∧ ∀ n, q j n z = Real.exp (-τ * childInfo (X z) i l n)

theorem ObservedJump.tail [IsProbabilityMeasure μ] {i l : ℕ}
    (h : ObservedJump μ X τ i l) (hτ : 0 < τ) (u : ℝ) :
    μ.real {z | u < (X z).jump i l} ≤ Real.exp (-τ*u) := by
  obtain ⟨A,q,F,s,hfam,hr⟩ := h
  let r := Real.exp (-τ*u)
  let B := ⋃ j ∈ s, A j ∩ {z | ∃ n, q j n z < r*q j 0 z}
  have hs : {z | u < (X z).jump i l} ≤ᵐ[μ] B := by
    filter_upwards [hr] with z hz
    rintro (hgt : u < (X z).jump i l)
    obtain ⟨hmax,j,hj,hz,hq⟩ := hz
    obtain ⟨_,⟨n,rfl⟩,hinc,_⟩ := hmax.exists_between hgt
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hz,n,?_⟩⟩
    dsimp [r]
    rw [hq,hq,← Real.exp_add,Real.exp_lt_exp]
    linarith [mul_lt_mul_of_pos_left hinc hτ]
  refine le_trans (b := μ.real B) ?_ (hfam.maximal (Real.exp_pos _).le)
  exact ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono_ae hs)

def CodeMoment (μ : Measure Ω) (Y : Ω → ℝ) (τ w C : ℝ) : Prop :=
  Integrable (fun z => Real.exp (τ*Y z)) μ ∧
    (∫ z, Real.exp (τ*Y z) ∂μ) ≤ C*Real.exp (τ*w)

theorem CodeMoment.tail [IsFiniteMeasure μ] {Y : Ω → ℝ} {w : ℝ}
    (h : CodeMoment μ Y τ w C) (hτ : 0 < τ) (u : ℝ) :
    μ.real {z | u < Y z} ≤ C * Real.exp (τ*(w-u)) := by
  have hmono : μ.real {z | u < Y z} ≤ μ.real {z | Real.exp (τ*u) ≤ Real.exp (τ*Y z)} :=
    measureReal_mono fun _ hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_of_lt hz) hτ.le)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => (Real.exp_pos _).le)) h.1 (Real.exp (τ*u))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (τ*u))
  refine ((mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans
    (hm.trans h.2)).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- A single accuracy on a single probability piece.  The exceptional
projection event is the genuinely geometric input from Section 5.1. -/
structure ObservationBounds (μ : Measure Ω) (X : Ω → Readout) (t β ε a τ C : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  scale : 0 < τ
  rate : 0 < a
  small : a ≤ τ*ε
  large : 1 ≤ C
  event : ∀ i l, 1 ≤ l → MeasurableSet {z | (X z).Fails t β ε i l}
  failure : ∀ i l, 1 ≤ l →
    μ.real {z | (X z).Fails t β ε i l} ≤ C * Real.exp (-a*l)
  landing_meas : ∀ i l, 1 ≤ l → Measurable fun z => (X z).landing i l
  landing : ∀ i l, 1 ≤ l → CodeMoment μ (fun z => (X z).landing i l) τ 0 C
  jump_meas : ∀ i l, 1 ≤ l → Measurable fun z => (X z).jump i l
  jump : ∀ i l, 1 ≤ l → ObservedJump μ X τ i l
  scalar : β = 1 → ∀ i l, 1 ≤ l → CodeMoment μ (fun z => (X z).project i l) τ l C

theorem ObservationBounds.tests (h : ObservationBounds μ X t β ε a τ C) :
    TestBounds μ X t β ε a C (Real.exp (-τ)) := by
  letI := h.prob
  have hC : 0 ≤ C := zero_le_one.trans h.large
  have hexp (l j : ℕ) : Real.exp (-τ*(ε*l+j)) ≤
      Real.exp (-a*l) * Real.exp (-τ)^j := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h.small (show (0:ℝ) ≤ l by positivity)]
  refine ⟨h.rate,hC,(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.scale),
    h.event,h.failure,h.landing_meas,?_,h.jump_meas,?_⟩
  · intro i l hl j
    have hL := (h.landing i l hl).tail h.scale (ε*l+j)
    rw [zero_sub,mul_neg,← neg_mul] at hL
    rw [mul_assoc]
    exact hL.trans (mul_le_mul_of_nonneg_left (hexp l j) hC)
  · intro i l hl j
    rw [mul_assoc]
    exact ((h.jump i l hl).tail h.scale _).trans
      ((hexp l j).trans (le_mul_of_one_le_left (by positivity) h.large))

theorem ObservationBounds.scalarTest (h : ObservationBounds μ X t 1 ε a τ C)
    {δ : ℝ} (hd : 0 < δ) : ScalarTest μ X δ := by
  letI := h.prob
  refine ⟨inferInstance,τ*δ,mul_pos h.scale hd,C,zero_le_one.trans h.large,?_⟩
  intro i m hm
  have hu := (h.scalar rfl i m hm).tail h.scale ((1+δ)*m)
  rw [show τ*((m:ℝ)-(1+δ)*m) = -(τ*δ)*m by ring] at hu
  exact hu

/-- The laws in the countable cover can be chosen afresh for every tolerance. -/
def Observations (μ : Measure Ω) (X : Ω → Readout) (t β : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧
    Covered μ (fun ν => ∃ a τ C, ObservationBounds ν X t β ε a τ C)

theorem Observations.tests (h : Observations μ X t β) : TestInput μ X t β := by
  intro η hη
  obtain ⟨e,he,he',ν,hν,hv⟩ := h η hη
  refine ⟨e,he,he',ν,hν,?_⟩
  intro i
  obtain ⟨a,τ,C,hi⟩ := hv i
  letI := hi.prob
  exact ⟨inferInstance,a,C,_,hi.tests⟩

theorem Observations.full (h : Observations μ X t β)
    (hfull : β = 1 → 1 ≤ t ∧ ∀ᵐ z ∂μ, JointReadout (X z) t) :
    FullBranch μ X t β := by
  intro hβ
  subst β
  refine ⟨(hfull rfl).1,(hfull rfl).2,?_⟩
  obtain ⟨_,_,_,ν,hν,hv⟩ := h 1 one_pos
  intro δ hd
  refine ⟨ν,hν,?_⟩
  intro i
  obtain ⟨_,_,_,hi⟩ := hv i
  exact hi.scalarTest hd

theorem Observations.adaptive (h : Observations μ X t β) (hb : Admissible b)
    (ht : 0 ≤ t) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hr : ∀ᵐ z ∂μ, Ready (X z) t)
    (hf : β = 1 → 1 ≤ t ∧ ∀ᵐ z ∂μ, JointReadout (X z) t) :
    ∀ᵐ z ∂μ, ∀ w : ℕ → ℕ, Fits w b → Settles (X z) t β w :=
  h.tests.adaptive hb ht hβ hβ' hr (h.full hf)

end SliceWindows
