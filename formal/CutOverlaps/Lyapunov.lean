import CutOverlaps.CodingInCore
import CutOverlaps.AngleCosts

/-! The Lyapunov exponent is an actual integral, in binary units.
Every letter is evaluated at the point of the following tail. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K)

def speed (x : Path A) := bits ‖deriv (g (x 0)) (s.point (shift 1 x))‖

def lyapunov (p : Process A) := ∫ x, s.speed x ∂p.law

variable [CompactSpace I] [Fintype A] [Nonempty A]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I)

include d live sub in
theorem derivative_range (x : Path A) (a : A) :
    d.C⁻¹ ≤ ‖deriv (g a) (s.point x)‖ ∧ ‖deriv (g a) (s.point x)‖ ≤ d.ρ := by
  have hx := Distortion.in_core s d.compact live sub d.forward x
  have bound := d.step a _ hx _ hx
  have high := bound.high
  rw [dslope_same] at high
  exact ⟨(inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le d.big)).mpr (bound.minimum.trans_eq (mul_comm _ _)),high⟩

include d live sub in
theorem speed_range (x : Path A) : bits d.ρ ≤ s.speed x ∧ s.speed x ≤ bits (d.C⁻¹) := by
  obtain ⟨a,b⟩ := s.derivative_range d live sub (shift 1 x) (x 0)
  have pos := inv_pos.mpr (zero_lt_one.trans_le d.big)
  exact ⟨bits_mono (pos.trans_le a) b,bits_mono pos a⟩

variable [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem measurable_speed : Measurable s.speed := by
  let m : 𝕜 × A → 𝕜 := fun z => deriv (g z.2) z.1
  have hm : Measurable m := measurable_from_prod_countable_left fun a => measurable_deriv (g a)
  have q := hm.comp (((coded_measurable s).comp (measurable_shift 1)).prodMk
    (measurable_pi_apply 0))
  exact q.norm.log.neg.div_const _

include d live sub in
theorem integrable_speed (p : Process A) : Integrable s.speed p.law := by
  apply Integrable.of_bound s.measurable_speed.aestronglyMeasurable (bits (d.C⁻¹))
  refine ae_of_all _ fun x => ?_
  have q := s.speed_range d live sub x
  have nn := bits_nonneg d.small.1.le d.small.2.le
  rw [Real.norm_of_nonneg (nn.trans q.1)]
  exact q.2

include d live sub in
theorem lyapunov_positive (p : Process A) : 0 < s.lyapunov p := by
  have pos : 0 < bits d.ρ :=
    div_pos (neg_pos.mpr (Real.log_neg d.small.1 d.small.2)) log_two_pos
  have a := integral_mono (integrable_const _)
    (s.integrable_speed d live sub p) (fun x => (s.speed_range d live sub x).1)
  rw [integral_const,probReal_univ,one_smul] at a
  exact pos.trans_le a

end CutOverlaps.Phase.Presentation
