import AtomicProfiles.Packets

/-! Realizing an exact recurrence when the spectral infimum vanishes.
The infimum need not come equipped with a minimizing packet. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory Function Filter Finset SpectralThresholds
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α} {m : ℕ}

lemma packet_convergence {F : ℕ → Packet μ T} {f : α → ℂ} (hf : MemLp f 2 μ)
    (he : Summable (fun j => squaredError f (F j))) :
    ∀ᵐ x ∂μ, Tendsto (fun j => (F j).value x) atTop (𝓝 (f x)) := by
  let g := fun j x => ‖(f - (F j).value) x‖^2
  have hi (j) : Integrable (g j) μ := sq_integrable (hf.sub (F j).mem)
  let G := fun j => (hi j).aemeasurable.mk (g j)
  have hG (j) : Measurable (G j) := (hi j).aemeasurable.measurable_mk
  have heq (j) : g j =ᵐ[μ] G j := (hi j).aemeasurable.ae_eq_mk
  have hi' (j) : Integrable (G j) μ := (hi j).congr (heq j)
  have hp (j) : 0 ≤ᵐ[μ] G j := by
    filter_upwards [heq j] with x hx
    rw [← hx]
    exact sq_nonneg _
  have hs : Summable (fun j => ∫ x, G j x ∂μ) :=
    he.congr (fun j => integral_congr_ae (heq j))
  filter_upwards [pointwise_summable hG hi' hp hs, ae_all_iff.mpr heq] with x hx hy
  have he' : (fun j => G j x) = (fun j => ‖(F j).value x - f x‖^2) := by
    funext j
    rw [← hy j]
    unfold g
    rw [Pi.sub_apply, norm_sub_rev]
  rw [he'] at hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hx.tendsto_atTop_zero.sqrt

theorem zero_recurrence {f : α → ℂ} (hT : MeasurePreserving T μ μ)
    (hf : MemLp f 2 μ) (h : bestSq μ T f m = 0) :
    ∃ w : Fin m → Circle, ∀ᵐ x ∂μ,
      eliminate (fun i => (w i:ℂ)) (fun n => f (T^[n] x)) 0 = 0 := by
  choose F hc he using fun j : ℕ => approximate μ T f m
    (show (0:ℝ) < (1/2:ℝ)^j by positivity)
  have hs : Summable (fun j => squaredError f (F j)) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).of_nonneg_of_le
        (fun j => squaredError_nonneg f (F j))
    intro j
    simpa only [h, zero_add] using he j
  exact cancelling_limit hT hc (packet_convergence hf hs)

end AtomicProfiles
