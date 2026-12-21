import PlanarPins.Scale
import PlanarPins.FreeLists

/-! One set of exponents for the diagonal, nearly parallel and transverse terms. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


structure Rates (t R C a A B H n M E : ℝ) : Prop where
  aperture : Scale R C (-margin t+2*xi t) a
  horizontal : Scale R C (-margin t+xi t) A
  vertical : Scale R C (4*eta t) B
  cutoff : Scale R C (12*eta t) H
  levels : Scale R C (margin t/1000) n
  mass : Scale R C (-2*margin t+4*xi t+eta t) M
  energy : Scale R C 0 E

def quadraticCost (C : ℝ) := C*(C*C)+(C*(C*C)+C*(C*C))*C

variable {t R C a A B H n M E : ℝ}
  {X I J F : Type*} [Fintype X] [Fintype I] [Fintype J] [MeasurableSpace F]
  {ν : Measure F} {T : AngularField X I ν H} {μ : Cloud X} {P : Channels X I J a A B}

theorem Rates.combined (h : Rates t R C a A B H n M E) (l : Line t) :
    Scale R (quadraticCost C) (-99*margin t/100) (M*H^2 + (a*H^2+n*(A*B))*E) := by
  have hx := l.x_le
  have hy := l.m
  unfold quadraticCost
  refine Scale.add ((h.mass.mul h.cutoff.sq).exponent ?_)
    ((Scale.mul (Scale.add ((h.aperture.mul h.cutoff.sq).exponent
      (f:=-99*margin t/100) ?_) ((h.levels.mul (h.horizontal.mul h.vertical)).exponent ?_))
      h.energy).exponent ?_)
  all_goals
    simp only [eta,add_zero]
    linarith only [hx,hy]

theorem Incidence.saving [IsProbabilityMeasure ν] (D : Incidence T μ P n M E)
    (h : Rates t R C a A B H n M E) (l : Line t) :
    Scale R (quadraticCost C) (-99*margin t/100) (∫ p, T.square μ p ∂ν) :=
  (h.combined l).smaller (integral_nonneg (fun p => sum_nonneg fun i _ =>
    sq_nonneg (T.score μ p i))) D.bound

end PlanarPins
