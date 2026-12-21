import PlanarPins.BadCount
import PlanarPins.Restoration
import PlanarPins.ArcError

/-! Angular scores coupled to the full radial interval through the high trace estimate. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

/-- Data at one pin parameter after the physical normalizations.
The active radial variable is rh, so index i is an integer unit interval.
All fixed operator and physical factors may first be divided out.
No exceptional frequency list is part of these data. -/
structure Observation {I : Type*} (index : I → ℤ) (t R C H K : ℝ) (score : I → ℝ) where
  Ω : Type*
  measurable : MeasurableSpace Ω
  measure : @Measure Ω measurable
  sfinite : letI := measurable; SFinite measure
  packet : letI := measurable; Packet measure
  data : letI := measurable; Data packet t R C
  phase : ∀ z, |2*π*packet.phase z| ≤ H
  density : I → ℝ → ℝ
  nonneg : ∀ i r, 0 ≤ density i r
  integrable : ∀ i, Integrable (density i) volume
  localize : ∀ i r, density i r ≠ 0 →
    r ∈ Set.Icc (index i:ℝ) (index i+1) ∧ |r| ≤ K*R^(topScale t)
  squares : ∀ i, (∫ r, density i r) ≤ score i
  response : ℝ → ℝ
  high : ∀ i r, density i r ≠ 0 → response r ≤ data.op 0 r + R^(-3*xi t/2)
  finite : ∀ i, Integrable (fun r => response r*density i r) volume

namespace Observation

attribute [local instance] Observation.measurable

variable {I : Type*} {t R C H K : ℝ} {index : I → ℤ} {score : I → ℝ}
    (O : Observation index t R C H K score)

def piece (i : I) := ∫ r, O.response r*O.density i r

theorem compare (i : I) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ r ∈ Set.Icc (index i:ℝ) (index i+1), |r| ≤ K*R^(topScale t) → O.data.op 0 r ≤ v) :
    O.piece i ≤ (v+R^(-3*xi t/2))*score i := by
  have hp := zero_lt_one.trans_le O.data.base
  have ha := (O.integrable i).const_mul (v+R^(-3*xi t/2))
  have he (r : ℝ) : O.response r*O.density i r ≤ (v+R^(-3*xi t/2))*O.density i r := by
    by_cases hr : O.density i r = 0
    · rw [hr,mul_zero,mul_zero]
    obtain ⟨h₁,h₂⟩ := O.localize i r hr
    exact mul_le_mul_of_nonneg_right ((O.high i r hr).trans
      (add_le_add (h r h₁ h₂) le_rfl)) (O.nonneg i r)
  have hh := integral_mono (O.finite i) ha he
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (O.squares i) (by positivity))

theorem selection [Fintype I] (h : Function.Injective index) :
    ∃ s : Finset I, (s.card:ℝ) ≤ countCost t C H K*R^(3*margin t/5) ∧
      ∀ i, O.piece i ≤ (C+2)*((if i ∈ s then 1 else R^(-xi t))*score i) := by
  letI := O.sfinite
  obtain ⟨s,hs,hg⟩ := O.data.selection O.phase index h K
  refine ⟨s,hs,?_⟩
  intro i
  have hn := O.data.pos
  have hb := O.data.base
  have hx := O.data.line.x
  have hm : 0 ≤ score i := (integral_nonneg (O.nonneg i)).trans (O.squares i)
  have hr := rpow_le_rpow_of_exponent_le hb (by linarith only [hx] : -3*xi t/2 ≤ -xi t)
  have hu := rpow_le_one_of_one_le_of_nonpos hb (by linarith only [hx] : -xi t ≤ 0)
  rw [←mul_assoc]
  by_cases hi : i ∈ s
  · rw [if_pos hi,mul_one]
    exact (O.compare i hn (fun r _ _ => O.data.global 0 (Nat.zero_le _) r)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hr,hu]) hm)
  · rw [if_neg hi]
    have hp := (rpow_pos_of_pos (zero_lt_one.trans_le hb) (-xi t)).le
    exact (O.compare i hp (hg i hi)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hr,mul_nonneg hn hp]) hm)

end Observation
end Trace

end PlanarPins
