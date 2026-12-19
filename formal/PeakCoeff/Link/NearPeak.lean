import PeakCoeff.Link.WordStop

/-! Stability and transfer of high Fourier values. The finite terminal
family can be chosen separately at every member of a sequence. -/
noncomputable section
namespace PeakLink
open PeakBridge Filter Topology

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : PeakSystem I V)

theorem nonexpansive_word {g : V →L[ℝ] V} (hg : g ∈ T.positive) (x : V) : ‖g x‖ ≤ ‖x‖ := by
  change g ∈ Submonoid.closure (Set.range T.L) at hg
  induction hg using Submonoid.closure_induction generalizing x with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    rw [T.ratio]
    exact mul_le_of_le_one_left (norm_nonneg _) ((T.upper i).trans T.β_lt.le)
  | one => exact le_rfl
  | mul f k _ _ hf hk => exact (hf _).trans (hk _)

omit [NormedSpace ℝ V] in
theorem big_of_close {x y : ℕ → V} (hy : Tendsto (fun n => ‖y n‖) atTop atTop)
    (he : Tendsto (fun n => ‖x n-y n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n‖) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1) hy)
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have h := norm_sub_norm_le (y n) (x n)
  rw [norm_sub_rev] at h
  change ‖y n‖ + -1 ≤ ‖x n‖
  linarith

theorem close_modulus {x y : ℕ → V} (he : Tendsto (fun n => ‖x n-y n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖T.F (x n)‖-‖T.F (y n)‖) atTop (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := T.regular
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using he.const_mul M) (fun _ => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans (hm _ _)

theorem extremal_lower {x y : ℕ → V} (hx : T.Extremal x)
    (hy : Tendsto (fun n => ‖y n‖) atTop atTop)
    (h : ∀ n, ‖T.F (x n)‖ ≤ ‖T.F (y n)‖) : T.Extremal y := by
  refine ⟨hy,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    filter_upwards [(tendsto_order.mp hx.2).1 b hb] with n hn
    exact hn.trans_le (h n)
  · intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    obtain ⟨R,hR⟩ := T.tail _ (sub_pos.mpr hc)
    filter_upwards [hy.eventually (eventually_ge_atTop R)] with n hn
    have u := hR _ hn
    rw [add_sub_cancel] at u
    exact u.trans_lt hcb

theorem terminal_extremal {x : ℕ → V} (hx : T.Extremal x)
    {U : Set (V →L[ℝ] V)} (hu : U.Finite) (hp : U ⊆ T.positive)
    {k : ℕ → V →L[ℝ] V} (hk : ∀ n, k n ∈ U) :
    T.Extremal (fun n => k n (x n)) := by
  constructor
  · apply tendsto_atTop.mpr
    intro b
    have h := hu.eventually_all.mpr (fun f hf =>
      (T.positive_extremal (hp hf) hx).1.eventually (eventually_ge_atTop b))
    filter_upwards [h] with n hn
    exact hn _ (hk n)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := hu.eventually_all.mpr (fun f hf =>
      Metric.tendsto_nhds.mp (T.positive_extremal (hp hf) hx).2 ε hε)
    filter_upwards [h] with n hn
    exact hn _ (hk n)

theorem transfer {x y z : ℕ → V} (hx : T.Extremal x)
    (hy : Tendsto (fun n => ‖y n‖) atTop atTop)
    (h : ∀ n, ‖T.F (x n)‖ ≤ ‖T.F (z n)‖)
    {U : Set (V →L[ℝ] V)} (hu : U.Finite) (hp : U ⊆ T.positive)
    {k : ℕ → V →L[ℝ] V} (hk : ∀ n, k n ∈ U)
    (he : Tendsto (fun n => ‖k n (z n)-y n‖) atTop (𝓝 0)) : T.Extremal y := by
  have hz := tendsto_atTop_mono (fun n => nonexpansive_word T (hp (hk n)) (z n))
    (big_of_close hy he)
  have hK := terminal_extremal T (extremal_lower T hx hz h) hu hp hk
  refine ⟨hy,?_⟩
  simpa only [sub_sub_cancel,sub_zero] using hK.2.sub (close_modulus T he)

end PeakLink
