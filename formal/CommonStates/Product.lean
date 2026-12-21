import CommonStates.OneFifth
import CommonStates.Support

/-!
# A joint law and its product of marginals

The reader's only hypotheses are measurability and agreement under the
joint law. Both the independent law and the Radon--Nikodym derivative
are the native Mathlib objects built from this joint law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates.Joint

universe u v w

variable {X : Type u} {Y : Type v} {S : Type w}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
variable (p : Measure (X × Y)) [IsProbabilityMeasure p]
variable {L : X → S} {R : Y → S} (hL : Measurable L) (hR : Measurable R)
  (he : ∀ᵐ x ∂p, L x.1 = R x.2)

section
variable [MeasurableSingletonClass S]

def experiment : Experiment (X × Y) S where
  p := p
  q := p.fst.prod p.snd
  probP := inferInstance
  probQ := inferInstanceAs (IsProbabilityMeasure (p.fst.prod p.snd))
  left := fun x => L x.1
  right := fun x => R x.2
  mLeft := hL.comp measurable_fst
  mRight := hR.comp measurable_snd
  agree := he
  independent := indepFun_prod hL hR
  sameLeft := by
    intro s
    change (p.fst.prod p.snd).real (Prod.fst ⁻¹' (L ⁻¹' {s})) =
      p.real (Prod.fst ⁻¹' (L ⁻¹' {s}))
    rw [measureReal_def, measureReal_def, ← Measure.fst_apply (hL (measurableSet_singleton s)),
      Measure.fst_prod, Measure.fst_apply (hL (measurableSet_singleton s))]
  sameRight := by
    intro s
    change (p.fst.prod p.snd).real (Prod.snd ⁻¹' (R ⁻¹' {s})) =
      p.real (Prod.fst ⁻¹' (L ⁻¹' {s}))
    rw [measureReal_def, ← Measure.snd_apply (hR (measurableSet_singleton s)), Measure.snd_prod,
      Measure.snd_apply (hR (measurableSet_singleton s)), ← measureReal_def]
    apply measureReal_congr
    filter_upwards [he] with x hx
    change (R x.2 = s) = (L x.1 = s)
    rw [hx]

def atoms (L : X → S) : Set S := {s | 0 < p.real {x | L x.1 = s}}

include hL hR he in
theorem count_from_tail (hp : p ≪ p.fst.prod p.snd)
    {C T : ℝ} (hC : C < 1 / 4) (hT : 0 < T)
    (ht : ∀ t > T, t ^ 2 * (p.fst.prod p.snd).real
      {x | t < (p.rnDeriv (p.fst.prod p.snd) x).toReal} ≤ C) :
    (atoms p L).Finite ∧
      ((atoms p L).ncard : ℝ) * (1 + Real.sqrt (1 - 4 * C)) ≤ 2 * T :=
  ((experiment p hL hR he).rn hp).count_of_tail hC hT ht

include hL hR he in
theorem count_from_centered (hp : p ≪ p.fst.prod p.snd)
    {C : ℝ} (hC : C < 1 / 4)
    (ht : ∀ t > (0 : ℝ), t ^ 2 * (p.fst.prod p.snd).real
      {x | t < |(p.rnDeriv (p.fst.prod p.snd) x).toReal - 1|} ≤ C) :
    (atoms p L).Finite ∧
      ((atoms p L).ncard : ℝ) * (1 - 2 * Real.sqrt C) ≤ 1 :=
  ((experiment p hL hR he).rn hp).count_of_centered hC ht

end

section
variable [MeasurableEq S]

include hL hR he in
theorem ae_atom (hp : p ≪ p.fst.prod p.snd) : ∀ᵐ x ∂p, L x.1 ∈ atoms p L :=
  (experiment p hL hR he).ae_positive hp

include hL hR he in
theorem constant_below_fifth (hp : p ≪ p.fst.prod p.snd)
    {C : ℝ} (hC : C < 1 / 5)
    (ht : ∀ t > (0 : ℝ), t ^ 2 * (p.fst.prod p.snd).real
      {x | t < |(p.rnDeriv (p.fst.prod p.snd) x).toReal - 1|} ≤ C) :
    ∃ s : S, ∀ᵐ x ∂p, L x.1 = s ∧ R x.2 = s := by
  have hall := ae_atom p hL hR he hp
  obtain ⟨x, hx⟩ := hall.exists
  have hsub : (atoms p L).Subsingleton :=
    ((experiment p hL hR he).rn hp).subsingleton_below_fifth hC ht
  refine ⟨L x.1, ?_⟩
  filter_upwards [hall, he] with y hy hy'
  exact ⟨hsub hy hx, hy'.symm.trans (hsub hy hx)⟩

end

end CommonStates.Joint
