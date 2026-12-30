module

public import PriceHull.Derivative

/-!
# The first-order comparison from CN alone

The upper comparison contains a difference quotient of a squared distance.
The midpoint lower bound in the two opposite directions forces equality in
the limit. We prove ordinary convergence before forming any metric tangent.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull

open Filter Topology Set RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
  (C : CN X) {f : E → X} {K : Set E} {a : E} (b : X)

def rescaledSq (f : E → X) (b : X) (a v : E) (t : ℝ) :=
  dist (C.join (f a) b t) (f (a + t • v)) ^ 2 / t ^ 2

def comparator (f : E → X) (b : X) (a v : E) (t : ℝ) :=
  (1-t) * ‖v‖ ^ 2 + sqDist f b a + (sqDist f b (a + t • v) - sqDist f b a) / t

theorem towards_mem (ha : a ∈ interior K) (v : E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • v ∈ K := by
  have h : Tendsto (fun t : ℝ => a + t • v) (𝓝[>] 0) (𝓝 a) := by
    simpa using (show Continuous (fun t : ℝ => a + t • v) by fun_prop).continuousAt
      (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact h.eventually (mem_interior_iff_mem_nhds.mp ha)

private theorem scaled_step (hf : FlatOn f K) (ha : a ∈ K)
    (v : E) {t : ℝ} (ht : 0 < t) (hv : a + t • v ∈ K) :
    dist (f a) (f (a + t • v)) = t * ‖v‖ := by
  rw [hf ha hv, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht]

theorem rescaled_upper (hf : FlatOn f K) (ha : a ∈ interior K) (v : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), rescaledSq C f b a v t ≤ comparator f b a v t := by
  filter_upwards [towards_mem ha v, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t hv ht
  have h := C.upper (f a) b (f (a + t • v)) t (Ioo_subset_Icc_self ht)
  rw [scaled_step hf (interior_subset ha) v ht.1 hv, dist_comm (f a) b] at h
  unfold rescaledSq comparator sqDist
  apply (div_le_iff₀ (pow_pos ht.1 2)).mpr
  refine h.trans_eq ?_
  have ht0 := ht.1.ne'
  field_simp
  ring

theorem rescaled_opposite (hf : FlatOn f K) (ha : a ∈ interior K) (v : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      2 * (‖v‖^2 + sqDist f b a) ≤ rescaledSq C f b a v t + rescaledSq C f b a (-v) t := by
  filter_upwards [towards_mem ha v, towards_mem ha (-v),
    Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t hp hm ht
  let y := C.join (f a) b t
  let p := f (a + t • v)
  let m := f (a + t • -v)
  have he : dist p m = 2 * (t * ‖v‖) := by
    unfold p m
    rw [hf hp hm, dist_eq_norm,
      show a + t • v - (a + t • -v) = (2 : ℝ) • (t • v) by module,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1]
    norm_num
  have hhalf : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hj : C.join p m (1/2) = f a := by
    apply C.unique _ _ _ hhalf
    · rw [he, scaled_step hf (interior_subset ha) v ht.1 hp]
      ring
    · rw [he, scaled_step hf (interior_subset ha) (-v) ht.1 hm, norm_neg]
      ring
  have h := C.upper p m y (1/2) hhalf
  rw [hj, he, dist_comm (f a) y, dist_comm p y, dist_comm m y] at h
  have hs : dist y (f a) = t * dist b (f a) := by
    rw [dist_comm b, C.start _ _ (Ioo_subset_Icc_self ht)]
  rw [hs] at h
  change 2 * (‖v‖^2 + dist b (f a)^2) ≤ dist y p ^ 2 / t^2 + dist y m ^ 2 / t^2
  rw [← add_div, le_div_iff₀ (pow_pos ht.1 2)]
  linarith

theorem comparator_limit (hd : DifferentiableAt ℝ (sqDist f b) a) (v : E) :
    Tendsto (comparator f b a v) (𝓝[>] 0)
      (𝓝 (‖v‖ ^ 2 + sqDist f b a + fderiv ℝ (sqDist f b) a v)) := by
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  unfold comparator
  simpa only [sub_zero, one_mul, id_eq] using
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub hid).mul_const (‖v‖ ^ 2)).add_const
      (sqDist f b a)).add (line_limit hd v)

theorem rescaled_limit (hf : FlatOn f K) (ha : a ∈ interior K)
    (hd : DifferentiableAt ℝ (sqDist f b) a) (v : E) :
    Tendsto (rescaledSq C f b a v) (𝓝[>] 0)
      (𝓝 (‖v‖ ^ 2 + sqDist f b a + fderiv ℝ (sqDist f b) a v)) := by
  have h := (comparator_limit b hd (-v)).const_sub (2 * (‖v‖ ^ 2 + sqDist f b a))
  rw [norm_neg, map_neg, show 2 * (‖v‖ ^ 2 + sqDist f b a) -
    (‖v‖ ^ 2 + sqDist f b a + -fderiv ℝ (sqDist f b) a v) =
      ‖v‖ ^ 2 + sqDist f b a + fderiv ℝ (sqDist f b) a v by ring] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h (comparator_limit b hd v) ?_
    (rescaled_upper C b hf ha v)
  filter_upwards [rescaled_opposite C b hf ha v, rescaled_upper C b hf ha (-v)] with t h₁ h₂
  exact sub_le_iff_le_add.mpr (h₁.trans (add_le_add_right h₂ _))

/-- Any realization of the tangent distances, along *any* filter refining
the positive germ, has the same Euclidean model against the base flat. -/
theorem tangent_distances [FiniteDimensional ℝ E] {Y : Type*} [MetricSpace Y]
    {u : Y} {base : E → Y} {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (hf : FlatOn f K) (ha : a ∈ interior K)
    (hd : DifferentiableAt ℝ (sqDist f b) a)
    (ht : ∀ v, Tendsto (rescaledSq C f b a v) l (𝓝 (dist u (base v) ^ 2))) :
    ∃ (w : E) (h : ℝ), ∀ v, dist u (base v) ^ 2 = ‖v-w‖^2 + h^2 := by
  obtain ⟨w,hw⟩ := riesz_derivative (fderiv ℝ (sqDist f b) a)
  have he (v : E) : dist u (base v) ^ 2 = ‖v-w‖ ^ 2 + (sqDist f b a - ‖w‖ ^ 2) := by
    rw [tendsto_nhds_unique (ht v) ((rescaled_limit C b hf ha hd v).mono_left hl),
      hw, norm_sub_sq_real]
    ring
  have hh : 0 ≤ sqDist f b a - ‖w‖ ^ 2 := by
    have h := he w
    rw [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at h
    exact h ▸ sq_nonneg _
  exact ⟨w, Real.sqrt _, fun v => by rw [Real.sq_sqrt hh, he]⟩

end PhasePrices.Hull
