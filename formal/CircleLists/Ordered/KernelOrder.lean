import CircleLists.Ordered.Empirical

/-! From all finite comparisons to the quadratic-form comparison for any pin probability. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
variable {A B : Matrix Z Z ℂ} {x : Z → ℂ} {C : ℝ}

structure Bounded (A : Matrix Z Z ℂ) (C : ℝ) : Prop where
  entries : Measurable (fun p : Z × Z => A p.1 p.2)
  bound : ∀ z y, ‖A z y‖ ≤ C

theorem Bounded.test {Y : Type*} [MeasurableSpace Y] {γ : Measure Y} {p q : Y → Z}
    (h : Bounded A C) (hx : MemLp x 2 ρ)
    (hp : MeasurePreserving p γ ρ) (hq : MeasurePreserving q γ ρ) :
    Integrable (fun v => formEntry A x (p v,q v)) γ := by
  have hu := (conj_lp (hx.comp_measurePreserving hp)).integrable_mul
    (hx.comp_measurePreserving hq)
  have hm : Measurable (fun v => A (p v) (q v)) :=
    h.entries.comp (hp.measurable.prodMk hq.measurable)
  have hv := hu.mul_bdd hm.aestronglyMeasurable
    (ae_of_all _ (fun v => h.bound (p v) (q v)))
  apply hv.re.congr
  refine ae_of_all _ (fun v => ?_)
  change (conj (x (p v)) * x (q v) * A (p v) (q v)).re =
    (conj (x (p v)) * (A (p v) (q v) * x (q v))).re
  rw [mul_assoc,mul_comm (x (q v))]

def energy (ρ : Measure Z) (A : Matrix Z Z ℂ) (x : Z → ℂ) :=
  ∫ p, formEntry A x p ∂(ρ.prod ρ)

theorem energy_mono [IsProbabilityMeasure ρ] {C' : ℝ} (ha : Bounded A C)
    (hb : Bounded B C') (hx : MemLp x 2 ρ)
    (he : ∀ n : ℕ, ∀ v : Fin (n+1) → Z, A.submatrix v v ≤ B.submatrix v v) :
    energy ρ A x ≤ energy ρ B x := by
  have hi (D : Matrix Z Z ℂ) {c : ℝ} (h : Bounded D c) :
      Integrable (formEntry D x) (ρ.prod ρ) :=
    h.test hx measurePreserving_fst measurePreserving_snd
  have hd (D : Matrix Z Z ℂ) {c : ℝ} (h : Bounded D c) :
      Integrable (fun z => formEntry D x (z,z)) ρ :=
    h.test hx (MeasurePreserving.id ρ) (MeasurePreserving.id ρ)
  unfold energy
  rw [←sub_nonneg,←integral_sub (hi B hb) (hi A ha)]
  exact empirical ((hi B hb).sub (hi A ha)) ((hd B hb).sub (hd A ha))
    (fun n v => formEntry_sum v x (he n v))

end Average

end CircleLists.Ordered
