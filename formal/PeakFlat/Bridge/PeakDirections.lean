import PeakFlat.Bridge.PeakSeparation

/-! A limiting direction of the Fourier peaks has a uniformly separated
positive orbit. Separation is relative to the norm of the image. -/

noncomputable section
namespace PeakBridge.PeakSystem
open Filter Topology

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : PeakSystem I V)

def Extremal (x : ℕ → V) : Prop :=
  Tendsto (fun n => ‖x n‖) atTop atTop ∧ Tendsto (fun n => ‖T.F (x n)‖) atTop (𝓝 T.θ)

theorem extremal_child {x : ℕ → V} (hx : T.Extremal x) (i : I) :
    T.Extremal (fun n => T.L i (x n)) := by
  have ht : Tendsto (fun n => ‖T.L i (x n)‖) atTop atTop := by
    refine tendsto_atTop.mpr (fun b => ?_)
    filter_upwards [hx.1.eventually (eventually_ge_atTop (b/T.a))] with n hn
    exact ((div_le_iff₀' T.a_pos).mp hn).trans (T.lower_child _ _)
  refine ⟨ht,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨c,hbc,hc⟩ := exists_between hb
    obtain ⟨R,δ,hδ,H⟩ := T.edge_control (sub_pos.mpr hc)
    filter_upwards [hx.1.eventually (eventually_ge_atTop R),
      (tendsto_order.mp hx.2).1 _ (sub_lt_self T.θ hδ)] with n hn hX
    have h := (H (x n) hn hX.le i).2
    rw [sub_sub_cancel] at h
    exact hbc.trans_le h
  · intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    obtain ⟨S,H⟩ := T.tail _ (sub_pos.mpr hc)
    filter_upwards [ht.eventually (eventually_ge_atTop S)] with n hn
    have h := H _ hn
    rw [add_sub_cancel] at h
    exact h.trans_lt hcb

def positive : Submonoid (V →L[ℝ] V) := Submonoid.closure (Set.range T.L)

theorem positive_extremal {g : V →L[ℝ] V} (hg : g ∈ T.positive)
    {x : ℕ → V} (hx : T.Extremal x) : T.Extremal (fun n => g (x n)) := by
  change g ∈ Submonoid.closure (Set.range T.L) at hg
  induction hg using Submonoid.closure_induction generalizing x with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    exact T.extremal_child hx i
  | one => exact hx
  | mul a b _ _ ha hb => exact ha (hb hx)

theorem extremal_relative {B η : ℝ} (hη : 0 < η)
    (h : ∀ x y, 1 ≤ ‖x-y‖ → B*‖x-y‖ ≤ ‖x‖ →
      T.pairValue x y < T.θ+T.θ-η)
    {x y : ℕ → V} (hx : T.Extremal x) (hy : T.Extremal y)
    {a b : V} (hab : a ≠ b) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (ha : Tendsto (fun n => r n • x n) atTop (𝓝 a))
    (hb : Tendsto (fun n => r n • y n) atTop (𝓝 b)) :
    ‖a‖ ≤ B*‖a-b‖ := by
  have hd := (ha.sub hb).norm
  have ht := hr.norm.eventually_lt (hd) (by
    rw [norm_zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hab))
  have hp := (hx.2.add hy.2).eventually (lt_mem_nhds (sub_lt_self _ hη))
  apply le_of_tendsto_of_tendsto ha.norm (hd.const_mul B)
  filter_upwards [ht,hp] with n hn hv
  change ‖r n‖ < ‖r n • x n-r n • y n‖ at hn
  change T.θ+T.θ-η < T.pairValue (x n) (y n) at hv
  change ‖r n • x n‖ ≤ B*‖r n • x n-r n • y n‖
  rw [← smul_sub,norm_smul] at hn
  have hD : 1 ≤ ‖x n-y n‖ := by
    by_contra! hlt
    exact hn.not_ge (mul_le_of_le_one_right (norm_nonneg _) hlt.le)
  have hi : ‖x n‖ < B*‖x n-y n‖ :=
    lt_of_not_ge (fun he => hv.not_ge (h _ _ hD he).le)
  rw [← smul_sub,norm_smul,norm_smul,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left hi.le (norm_nonneg _)

def Separated (u : V) (B : ℝ) : Prop := ∀ g ∈ T.positive, ∀ h ∈ T.positive,
  g u ≠ h u → ‖g u‖ ≤ B*‖g u-h u‖

theorem separated_direction {x : ℕ → V} (hx : T.Extremal x) {u : V}
    (hu : Tendsto (fun n => ‖x n‖⁻¹ • x n) atTop (𝓝 u)) :
    ∃ B : ℝ, 0 < B ∧ T.Separated u B := by
  obtain ⟨B,η,hB,hη,H⟩ := T.relative_exclusion
  refine ⟨B,hB,fun g hg h hh hne => ?_⟩
  have he (L : V →L[ℝ] V) : Tendsto (fun n => ‖x n‖⁻¹ • L (x n)) atTop (𝓝 (L u)) := by
    simpa only [Function.comp_def,map_smul] using (L.continuous.tendsto u).comp hu
  exact T.extremal_relative hη H (T.positive_extremal hg hx) (T.positive_extremal hh hx) hne
    (tendsto_inv_atTop_zero.comp hx.1) (he g) (he h)

end PeakBridge.PeakSystem
