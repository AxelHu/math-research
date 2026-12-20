import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Real multipliers for positive words in a linearizing coordinate. -/

noncomputable section
open Filter Set Topology Function

namespace RealMultipliers

/-- A semigroup of holomorphic self-embeddings. The image bound is individual. -/
structure System (U : Set ℂ) (S : Set (ℂ → ℂ)) : Prop where
  op : IsOpen U
  conn : IsPreconnected U
  comp : ∀ {g w}, g ∈ S → w ∈ S → g ∘ w ∈ S
  maps : ∀ {g}, g ∈ S → MapsTo g U U
  hol : ∀ {g}, g ∈ S → AnalyticOnNhd ℂ g U
  inj : ∀ {g}, g ∈ S → InjOn g U
  reg : ∀ {g}, g ∈ S → ∀ {z}, z ∈ U → deriv g z ≠ 0
  bounded : ∀ {g}, g ∈ S → ∃ C : ℝ, ∀ z ∈ U, ‖g z‖ ≤ C
  fixed : ∀ {g}, g ∈ S → ∃ z ∈ U, g z = z ∧ (deriv g z).im = 0

/-- A distinguished generator acts by a real scalar on the domain.
The scalar can have either sign. -/
structure Normalized (U : Set ℂ) (S : Set (ℂ → ℂ)) (a : ℝ) : Prop extends
    System U S where
  zero : (0 : ℂ) ∈ U
  ne : a ≠ 0
  small : ‖a‖ < 1
  linear : ∃ f ∈ S, ∀ z ∈ U, f z = (a : ℂ) * z
  moves : ∃ b ∈ S, b 0 ≠ 0

def orbit (S : Set (ℂ → ℂ)) : Set ℂ := {z | ∃ w ∈ S, w 0 = z}

def HomotheticOn (U : Set ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∃ d : ℂ, ∀ z ∈ U, g z = (c : ℂ) * z + d

theorem ofReal_re_of_im {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext (by simp) (by simp [h])

theorem im_zero_of_mul {z w : ℂ} (hw : w ≠ 0) (hi : w.im = 0)
    (h : (z * w).im = 0) : z.im = 0 := by
  have hr : w.re ≠ 0 := fun hr => hw (Complex.ext hr hi)
  simpa [Complex.mul_im, hi, hr] using h

variable {U : Set ℂ} {S : Set (ℂ → ℂ)} {a : ℝ}

namespace Normalized

variable (H : Normalized U S a)
include H

theorem zero_mem : (0 : ℂ) ∈ orbit S := by
  obtain ⟨f, hf, he⟩ := H.linear
  exact ⟨f, hf, by simpa using he 0 H.zero⟩

theorem orbit_subset : orbit S ⊆ U := by
  rintro z ⟨g, hg, rfl⟩
  exact H.maps hg H.zero

theorem preserves {g : ℂ → ℂ} (hg : g ∈ S) : MapsTo g (orbit S) (orbit S) := by
  rintro z ⟨w, hw, rfl⟩
  exact ⟨g ∘ w, H.comp hg hw, rfl⟩

theorem scaled_word {g : ℂ → ℂ} (hg : g ∈ S) (n : ℕ) :
    ∃ w ∈ S, ∀ z ∈ U, w z = (a : ℂ) ^ n * g z := by
  obtain ⟨f, hf, he⟩ := H.linear
  induction n with
  | zero => exact ⟨g, hg, fun _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hew⟩ := ih
    refine ⟨f ∘ w, H.comp hf hw, fun z hz => ?_⟩
    rw [comp_apply, he _ (H.maps hw hz), hew _ hz, pow_succ', mul_assoc]

theorem scaled_orbit {z : ℂ} (hz : z ∈ orbit S) (n : ℕ) :
    (a : ℂ) ^ n * z ∈ orbit S := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨w, hw, he⟩ := H.scaled_word hg n
  exact ⟨w, hw, he _ H.zero⟩

theorem contracted {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => (a : ℂ) ^ n * z) atTop (𝓝[≠] (0 : ℂ)) := by
  have ha : ‖(a : ℂ)‖ < 1 := by simpa using H.small
  have hne : (a : ℂ) ≠ 0 := by exact_mod_cast H.ne
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
    mul_ne_zero (pow_ne_zero _ hne) hz⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).mul_const z

theorem scaled_fixed {g : ℂ → ℂ} (hg : g ∈ S) (n : ℕ) :
    ∃ z ∈ U, z = (a : ℂ) ^ n * g z ∧ (deriv g z).im = 0 := by
  obtain ⟨w, hw, he⟩ := H.scaled_word hg n
  obtain ⟨z, hz, hf, hi⟩ := H.fixed hw
  refine ⟨z, hz, hf.symm.trans (he z hz), ?_⟩
  have hd := (((H.hol hg z hz).differentiableAt.hasDerivAt).const_mul
    ((a : ℂ) ^ n)).congr_of_eventuallyEq
      (show w =ᶠ[𝓝 z] fun t => (a : ℂ) ^ n * g t from
        (H.op.eventually_mem hz).mono fun t ht => he t ht)
  rw [hd.deriv, mul_comm] at hi
  apply im_zero_of_mul (w := (a : ℂ) ^ n) (pow_ne_zero _ (by exact_mod_cast H.ne)) _ hi
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

/-- Fixed points of the words with a long linear prefix approach the origin. -/
theorem real_zero {g : ℂ → ℂ} (hg : g ∈ S) : (deriv g 0).im = 0 := by
  obtain ⟨C, hC⟩ := H.bounded hg
  choose z hz he hi using H.scaled_fixed hg
  have ha : ‖(a : ℂ)‖ < 1 := by simpa using H.small
  have ht : Tendsto z atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖(a : ℂ) ^ n‖ * C) (fun n => ?_) ?_
    · calc
        ‖z n‖ = ‖(a : ℂ) ^ n‖ * ‖g (z n)‖ := by
          rw [← norm_mul, ← he n]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC _ (hz n)) (norm_nonneg _)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).norm.mul_const C
  have hd := (H.hol hg 0 H.zero).deriv.continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hd)
    (tendsto_const_nhds.congr fun n => (hi n).symm)

theorem real_orbit {g : ℂ → ℂ} (hg : g ∈ S) {z : ℂ} (hz : z ∈ orbit S) :
    (deriv g z).im = 0 := by
  obtain ⟨w, hw, rfl⟩ := hz
  have he := H.real_zero (H.comp hg hw)
  have hd := ((H.hol hg _ (H.maps hw H.zero)).differentiableAt.hasDerivAt.comp 0
    (H.hol hw _ H.zero).differentiableAt.hasDerivAt).deriv
  rw [hd] at he
  exact im_zero_of_mul (H.reg hw H.zero) (H.real_zero hw) he

end Normalized
end RealMultipliers
