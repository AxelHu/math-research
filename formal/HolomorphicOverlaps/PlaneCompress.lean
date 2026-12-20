import HolomorphicOverlaps.PlaneFlow

/-!
# Compressing quadratic motions into an arbitrary small ball

For one fixed compact path family the entire trajectory is compressed
inside the working domain. The admissible scales form a neighborhood
of zero on the right, so finitely many stages use a common scale.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Metric Topology

def zoom (p : ℂ) (a : ℝ) (z : ℂ) : ℂ := p + (a : ℂ) * (z - p)

variable {p z : ℂ} {a : ℝ} {D J K : Set ℂ}

lemma zoom_continuous (p : ℂ) (a : ℝ) : Continuous (zoom p a) := by
  unfold zoom
  fun_prop

lemma zoom_norm (p : ℂ) (ha : 0 ≤ a) (z : ℂ) : dist (zoom p a z) p = a * dist z p := by
  rw [dist_eq_norm, zoom, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ha, dist_eq_norm]

lemma zoom_left (p : ℂ) (ha : 0 < a) (z : ℂ) : zoom p a⁻¹ (zoom p a z) = z := by
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  simp [zoom, hn]

lemma zoom_right (p : ℂ) (ha : 0 < a) (z : ℂ) : zoom p a (zoom p a⁻¹ z) = z := by
  simpa using zoom_left p (inv_pos.mpr ha) z

lemma zoom_small (ho : IsOpen D) (hp : p ∈ D) (hc : IsCompact K) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, zoom p s '' K ⊆ D := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn
    (f := fun z => z - p) (continuous_id.sub continuous_const).continuousOn
  have ht : Tendsto (fun s : ℝ => s * M) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.mul_const M
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hr)] with s ha hv
  rintro _ ⟨z, hz, rfl⟩
  apply hs
  rw [mem_ball, zoom_norm p (le_of_lt ha), dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (hM _ hz) (le_of_lt ha)).trans_lt hv

lemma conjugate_quadratic (p A B C : ℂ) (ha : 0 < a) :
    ∃ a' b' c' : ℂ, ∀ z : ℂ, (a : ℂ) * quadratic A B C z =
      quadratic a' b' c' (zoom p a z) := by
  let v : ℂ := ((a : ℂ) - 1) * p
  refine ⟨a * A + B * v + C * v^2 / a, B + 2 * C * v / a, C / a, ?_⟩
  intro z
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold quadratic zoom
  dsimp [v]
  field_simp
  ring

lemma zoom_paths {A B C : ℂ} {T : ℝ} {X : ℝ → ℂ → ℂ}
    (hp : Paths (quadratic A B C) J K T X) (p : ℂ) (ha : 0 < a) :
    ∃ a' b' c' : ℂ, Paths (quadratic a' b' c') (zoom p a '' J) (zoom p a '' K) T
      (fun t => zoom p a ∘ X t ∘ zoom p a⁻¹) := by
  obtain ⟨a', b', c', he⟩ := conjugate_quadratic p A B C ha
  refine ⟨a', b', c', hp.time, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, zoom_left p ha, hp.start x hx]
  · rintro _ ⟨x, hx, rfl⟩ t ht
    simp only [Function.comp_apply, zoom_left p ha]
    exact mem_image_of_mem _ (hp.inside x hx t ht)
  rintro _ ⟨x, hx, rfl⟩ t ht
  simp only [Function.comp_apply, zoom_left p ha, ← he]
  exact (((hp.equation x hx t ht).sub_const p).const_mul (a : ℂ)).const_add p

end HolomorphicOverlaps
