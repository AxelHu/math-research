import CircleLists.Ordered.PinEnergy

/-! Fubini pairing for the two integral transforms under the same majorization assumptions. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
variable {ρ : Measure Z} {ν : Measure W} {u : Z → W → ℂ} {g : W → ℝ} {x : Z → ℂ}

variable {b : W → ℂ}

def forward (ν : Measure W) (u : Z → W → ℂ) (b : W → ℂ) (z : Z) :=
  ∫ w, u z w * b w ∂ν

theorem pairing_integrable (hu : Majorized ν u g) (hx : Integrable x ρ) (hb : MemLp b 2 ν) :
    Integrable (Function.uncurry (fun z w => conj (x z) * (u z w * b w))) (ρ.prod ν) := by
  have hk : Integrable (fun w => ‖g w‖ * ‖b w‖) ν :=
    hu.envelope.norm.integrable_mul hb.norm
  apply (hx.norm.mul_prod hk).mono'
  · have hm : AEStronglyMeasurable (fun p : Z × W => conj (x p.1)) (ρ.prod ν) :=
      (conj_int hx).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hn : AEStronglyMeasurable (fun p : Z × W => b p.2) (ρ.prod ν) :=
      hb.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact hm.mul (hu.joint.aestronglyMeasurable.mul hn)
  · refine ae_of_all _ (fun p => ?_)
    change ‖conj (x p.1) * (u p.1 p.2 * b p.2)‖ ≤ ‖x p.1‖ * (‖g p.2‖ * ‖b p.2‖)
    rw [norm_mul,RCLike.norm_conj,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hu.bound _ _) (norm_nonneg _)) (norm_nonneg _)

theorem pairing [SFinite ρ] [SFinite ν]
    (hu : Majorized ν u g) (hx : Integrable x ρ) (hb : MemLp b 2 ν) :
    (∫ z, conj (x z) * forward ν u b z ∂ρ) =
      ∫ w, conj (adjoint ρ u x w) * b w ∂ν := by
  have h := pairing_integrable hu hx hb
  let t z w := conj (x z) * (u z w * b w)
  have hv (z : Z) : conj (x z) * forward ν u b z = ∫ w, t z w ∂ν :=
    (integral_const_mul _ _).symm
  have hk (w : W) : (∫ z, t z w ∂ρ) = conj (adjoint ρ u x w) * b w := by
    rw [adjoint]
    erw [←integral_conj,←integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [t,map_mul,starRingEnd_self_apply]
    ring
  simp_rw [hv,←hk]
  exact integral_integral_swap h

end Average

end CircleLists.Ordered
