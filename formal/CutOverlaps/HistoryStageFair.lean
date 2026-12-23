import CutOverlaps.HistoryStageDraw

/-! Independent records can be placed on either side of a
uniform coordinate. No positivity of individual atoms is needed. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Route

variable {s : ℕ} {X Y Z : Type*}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν]

theorem Uniform.left {i : X → Fin s} {c : X → Z}
    (h : Uniform μ i c) (ν : Measure Y) [IsProbabilityMeasure ν] :
    Uniform (μ.prod ν) (fun z => i z.1) (fun z => (c z.1,z.2)) := by
  intro f
  rw [integral_prod_symm _ Integrable.of_finite,integral_prod_symm _ Integrable.of_finite,
    ←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => h (fun x => f (x,y)))

theorem Uniform.right {i : Y → Fin s} {c : Y → Z}
    (h : Uniform ν i c) (μ : Measure X) [IsProbabilityMeasure μ] :
    Uniform (μ.prod ν) (fun z => i z.2) (fun z => (z.1,c z.2)) := by
  intro f
  rw [integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite,
    ←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => h (fun y => f (x,y)))

end CutOverlaps.History.Route

namespace CutOverlaps.History.Cylinder
open ProbabilityTheory Route

variable (s : ℕ) [NeZero s]

theorem fair_coin : Uniform (coin s) id (fun _ => ()) := by
  intro f
  have p : (0:ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have pm (j : Fin s) : (coin s).real {j} = (s:ℝ)⁻¹ := by
    rw [measureReal_def,coin,uniformOn_univ]
    simp
  rw [integral_const,probReal_univ,one_smul,integral_fintype Integrable.of_finite,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pm,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
  rfl

theorem fair₁ : Uniform (ticket s) Prod.fst Prod.snd :=
  ((fair_coin s).left ((coin s).prod (coin s))).map Prod.snd

theorem fair₂ : Uniform (ticket s) (fun e => e.2.1) (fun e => (e.1,e.2.2)) :=
  (((fair_coin s).left (coin s)).right (coin s)).map (fun e => (e.1,e.2.2))

theorem fair₃ : Uniform (ticket s) (fun e => e.2.2) (fun e => (e.1,e.2.1)) :=
  (((fair_coin s).right (coin s)).right (coin s)).map (fun e => (e.1,e.2.1))

end CutOverlaps.History.Cylinder
