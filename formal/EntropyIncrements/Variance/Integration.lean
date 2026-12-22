import EntropyIncrements.Variance.ChannelTrace

/-!
# Integration over the common noise

A single integrable function, a quadratic plus a constant, bounds all
three statistics at every stage. No moment of the original sum or either
independent factor is assumed.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

open MeasureTheory Correlated
namespace Factor
universe u
variable (F : Factor.{u} ℝ)

def majorant (g : ℝ) :=
  F.law.mean (F.law.cap (g^2)) / F.law.mass F.rectangles 0

theorem majorant_integrable : Integrable F.majorant std := by
  unfold majorant
  simp_rw [Law.mean_cap]
  exact (std_square_add_integrable _).div_const _

theorem raw_le (n : ℕ) (t g : ℝ) : F.raw n t g ≤ F.majorant g := by
  let c := F.law.cap (g^2)
  have hc (a : F.Label) : 0 ≤ F.law.p a * c a :=
    mul_nonneg (F.law.pos a).le (F.law.cap_pos (sq_nonneg _) _)
  unfold raw Law.cut majorant
  refine (div_le_div_of_nonneg_right ?_ (F.law.mass_pos _ _).le).trans
    (div_le_div_of_nonneg_left (tsum_nonneg hc) (F.law.mass_pos F.rectangles 0)
      (F.law.mass_mono F.rectangles (Nat.zero_le _)))
  refine le_trans ?_ ((F.law.cap_sum (g^2)).sum_le_tsum (F.rectangles.cells n) (fun i _ => hc i))
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (F.local_bound t g n a ha)
    (F.law.pos a).le

theorem square_range (n : ℕ) (t g : ℝ) :
    0 ≤ F.square n t g ∧ F.square n t g ≤ F.raw n t g :=
  ⟨sq_nonneg _,F.first_le_second n _⟩

theorem increment_range (n : ℕ) (t g : ℝ) :
    0 ≤ F.increment n t g ∧ F.increment n t g ≤ F.raw n t g :=
  ⟨F.finite_nonneg n _,F.finite_le_second n _⟩

theorem raw_integrable (n : ℕ) (t : ℝ) : Integrable (F.raw n t) std := by
  rw [F.raw_identity]
  exact energy_int _ (sample_memLp _ _ (F.wn_pos n) (F.wn_sum n) t)

theorem square_integrable (n : ℕ) (t : ℝ) : Integrable (F.square n t) std := by
  rw [F.square_identity]
  exact (avg_mem _ (sample_memLp _ _ (F.wn_pos n) (F.wn_sum n) t)).integrable_sq

theorem increment_integrable (n : ℕ) (t : ℝ) : Integrable (F.increment n t) std := by
  rw [F.increment_identity]
  have h := energy_int (F.wn n) (centered_mem (weight (F.v n)) (project_mem (F.v n) kept
    (sample_memLp _ (F.Yn n) (F.wn_pos n) (F.wn_sum n) t)))
  simpa only [centered,project_avg (F.v_sum n)] using h

theorem integrate {t : ℝ} {f : ℕ → ℝ → ℝ} {L : ℝ → ℝ}
    (hi : ∀ n, Integrable (f n) std)
    (hr : ∀ n g, 0 ≤ f n g ∧ f n g ≤ F.raw n t g)
    (ht : ∀ g, Tendsto (fun n => f n g) atTop (𝓝 (L g))) :
    Integrable L std ∧
      Tendsto (fun n => ∫ g, f n g ∂std) atTop (𝓝 (∫ g, L g ∂std)) := by
  have hb (n : ℕ) (g : ℝ) : ‖f n g‖ ≤ F.majorant g := by
    rw [Real.norm_of_nonneg (hr n g).1]
    exact (hr n g).2.trans (F.raw_le n t g)
  have hm := fun n => (hi n).aestronglyMeasurable
  have hl := ae_of_all std ht
  refine ⟨F.majorant_integrable.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,
    tendsto_integral_of_dominated_convergence _ hm F.majorant_integrable
      (fun n => ae_of_all _ (hb n)) hl⟩
  exact ae_of_all _ fun g => le_of_tendsto' (ht g).norm (fun n => hb n g)

theorem raw_integral (t : ℝ) : Integrable (F.totalAt t) std ∧
    Tendsto (fun n => ∫ g, F.raw n t g ∂std) atTop (𝓝 (∫ g, F.totalAt t g ∂std)) :=
  F.integrate (fun n => F.raw_integrable n t)
    (fun n g => ⟨(F.square_range n t g).1.trans (F.square_range n t g).2,le_rfl⟩)
    (F.raw_limit t)

theorem square_integral (t : ℝ) : Integrable (F.baseAt t) std ∧
    Tendsto (fun n => ∫ g, F.square n t g ∂std) atTop (𝓝 (∫ g, F.baseAt t g ∂std)) :=
  F.integrate (fun n => F.square_integrable n t) (fun n => F.square_range n t)
    (F.square_limit t)

theorem gain_integral (t : ℝ) : Integrable (F.gainAt t) std ∧
    Tendsto (fun n => ∫ g, F.increment n t g ∂std) atTop (𝓝 (∫ g, F.gainAt t g ∂std)) :=
  F.integrate (fun n => F.increment_integrable n t) (fun n => F.increment_range n t)
    (F.increment_limit t)

end Factor

end EntropyIncrements.Gauss.Factors
