import SpectralThresholds.Systems

/-! The mean absolute chord is controlled by its squared mean on
every invariant component. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

lemma energy_pair {f g u : α → ℂ} (T : α → α)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hu : MemLp u 2 μ)
    (h : ∀ x, ‖u x‖ ≤ ‖f x‖ + ‖g x‖) :
    ∀ᵐ x ∂μ, energy μ T u x ≤ 2 * (energy μ T f x + energy μ T g x) := by
  let F := fun x => ‖f x‖^2
  let G := fun x => ‖g x‖^2
  have hF : Integrable F μ := sq_integrable hf
  have hG : Integrable G μ := sq_integrable hg
  have hs := (hF.add hG).smul (2 : ℝ)
  have hm : (fun x => ‖u x‖^2) ≤ᵐ[μ] (2 : ℝ) • (F+G) := by
    refine Eventually.of_forall fun x => ?_
    change ‖u x‖^2 ≤ 2*(‖f x‖^2+‖g x‖^2)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (h x) 2,
      sq_nonneg (‖f x‖-‖g x‖)]
  filter_upwards [condExp_mono (m := invariants T) (sq_integrable hu) hs hm,
    condExp_smul (μ := μ) (2 : ℝ) (F+G) (invariants T),
    condExp_add hF hG (invariants T)] with x hx hs' ha
  rw [hs', Pi.smul_apply, ha] at hx
  exact hx

variable [IsFiniteMeasure μ]

lemma shift_energy {f : α → ℂ} (hT : MeasurePreserving T μ μ) (hf : MemLp f 2 μ)
    (h : ℕ) :
    ∀ᵐ x ∂μ, energy μ T (shiftDiff T h f) x ≤ 4 * energy μ T f x := by
  have he := energy_pair T (hf.comp_measurePreserving (hT.iterate h)) hf
    (shift_mem hT hf h) fun x => norm_sub_le _ _
  have hh : energy μ T (f ∘ T^[h]) =ᵐ[μ] energy μ T f :=
    mean_shift hT (sq_integrable hf) h
  filter_upwards [he, hh] with x hx hx'
  rw [hx'] at hx
  linarith only [hx]

lemma Coordinate.concentration {e : α → ℂ} {b : ℕ}
    (he : Coordinate μ T b e) (h : ℕ) :
    ∀ᵐ x ∂μ, μ[fun y => ‖shiftDiff T h e y‖ | invariants T] x ≤
        (b : ℝ) / 2 * displacement μ T e h x := by
  let d := fun x => ‖shiftDiff T h e x‖
  let q := fun x => d x ^ 2
  let c := (b : ℝ) * (b - (1 : ℝ)) / 2
  have hd : Integrable d μ := (shift_mem he.preserve he.mem h).norm.integrable (by norm_num)
  have hq : Integrable q μ := sq_integrable (shift_mem he.preserve he.mem h)
  have hd' := (he.preserve.integrable_comp hd.aestronglyMeasurable).mpr hd
  have ht : (b : ℝ) • d ≤ᵐ[μ] d ∘ T + c • q := by
    refine Eventually.of_forall fun x => ?_
    change b*‖e (T^[h] x)-e x‖ ≤ ‖e (T^[h] (T x))-e (T x)‖ + c * ‖e (T^[h] x)-e x‖^2
    rw [← iterate_succ_apply, iterate_succ_apply', he.step, he.step]
    exact chord_step (he.unit _) (he.unit _) b
  have hi := condExp_mono (m := invariants T) (hd.smul (b : ℝ))
    (hd'.add (hq.smul c)) ht
  have hs : μ[d ∘ T | invariants T] =ᵐ[μ] μ[d | invariants T] :=
    mean_shift he.preserve hd 1
  filter_upwards [hi, hs, condExp_smul (μ := μ) (b : ℝ) d (invariants T),
    condExp_add hd' (hq.smul c) (invariants T),
    condExp_smul (μ := μ) c q (invariants T)] with x hx h₁ h₂ h₃ h₄
  rw [h₂, h₃, Pi.add_apply, h₁, h₄] at hx
  change (b : ℝ)*μ[d | invariants T] x ≤
    μ[d | invariants T] x + c*μ[q | invariants T] x at hx
  change μ[d | invariants T] x ≤ (b : ℝ)/2*μ[q | invariants T] x
  have hb : (2 : ℝ) ≤ b := by exact_mod_cast he.radix
  apply le_of_mul_le_mul_left _ (show 0 < (b : ℝ)-1 by linarith)
  unfold c at hx
  linarith only [hx]

end SpectralThresholds
