import AnalyticOverlaps.FieldKoenigs

/-!
# The normalized iterates and the real structure
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function
open scoped ComplexConjugate

variable {Ω : Set ℂ} {F : ℂ → ℂ} {c a z : ℂ} {ρ : ℝ}

lemma Attractor.normalized_iterates (h : Attractor Ω F c a ρ) (hz : z ∈ Ω) :
    Tendsto (fun n : ℕ => (F^[n] z - c) / a ^ n) atTop (𝓝 (koenigs F c a z)) := by
  have ht := (h.product_analytic c h.center).continuousAt.tendsto.comp (h.approaches hz)
  rw [h.product_center] at ht
  have hu := (tendsto_const_nhds (x := koenigs F c a z)).div ht one_ne_zero
  rw [div_one] at hu
  apply hu.congr'
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with n hn
  apply (div_eq_div_iff hn (pow_ne_zero n h.regular)).mpr
  rw [mul_comm (koenigs F c a z), ← h.orbit_coordinate hz]
  rfl

lemma RealOn.iterate (hr : RealOn Ω F) (hm : MapsTo F Ω Ω) (n : ℕ) : RealOn Ω (F^[n]) := by
  induction n with
  | zero => exact fun x _ => Complex.ofReal_im x
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hr.comp ih (hm.iterate n)

lemma Attractor.coordinate_real {b r : ℝ} (h : Attractor Ω F b r ρ) (hr : RealOn Ω F) :
    RealOn Ω (koenigs F b r) := by
  intro x hx
  have ht := h.normalized_iterates hx
  have hconj := Complex.continuous_conj.continuousAt.tendsto.comp ht
  apply Complex.conj_eq_iff_im.mp
  apply tendsto_nhds_unique hconj
  apply ht.congr
  intro n
  simp only [Function.comp_apply, map_div₀, map_sub, map_pow, Complex.conj_ofReal,
    Complex.conj_eq_iff_im.mpr (hr.iterate h.maps n x hx)]

lemma RealOn.reflect (hr : RealOn Ω F) (hf : AnalyticOnNhd ℂ F Ω)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hs : MapsTo conj Ω Ω)
    {b : ℝ} (hb : (b : ℂ) ∈ Ω) (hz : z ∈ Ω) : F (conj z) = conj (F z) := by
  let g := conj ∘ F ∘ conj
  have hd : DifferentiableOn ℂ g Ω := by
    intro x hx
    exact (differentiableAt_conj_conj_iff.mpr
      (hf _ (hs hx)).differentiableAt).differentiableWithinAt
  have hm : (b : ℂ) ∈ closure ({u | F u = g u} \ {(b : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    obtain ⟨r, hr', hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hb)
    intro ε he
    let t := min r ε / 2
    have ht : 0 < t := by unfold t; positivity
    have htt : t < min r ε := by unfold t; linarith [lt_min hr' he]
    have hv : dist ((b + t : ℝ) : ℂ) b = t := by
      rw [dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht]
    have hx := hsub (mem_ball.mpr (hv.trans_lt (htt.trans_le (min_le_left _ _))))
    refine ⟨(b + t : ℝ), ⟨?_, ?_⟩, ?_⟩
    · change F _ = conj (F (conj ((b + t : ℝ) : ℂ)))
      rw [Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.mpr (hr _ hx)).symm
    · exact dist_pos.mp (hv.symm ▸ ht)
    · rw [dist_comm, hv]
      exact htt.trans_le (min_le_right _ _)
  have he := hf.eqOn_of_preconnected_of_mem_closure (hd.analyticOnNhd ho) hc hb hm
  simpa [g] using he (hs hz)

end AnalyticOverlaps.Field
