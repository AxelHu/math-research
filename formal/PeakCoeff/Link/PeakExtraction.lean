import PeakCoeff.Link.AbsoluteIsolation

/-! Extract an actual peak in every fixed rescaled annulus met by
extremizers. Projection is used only for compactness. The final
approximation holds in the original frequency space. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology Metric
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G)

def reduce (a : G) (x : V) : peakSpace T := P.act a ((peakSpace T).orthogonalProjection x)

theorem reduce_bound (a : G) (x : V) :
    ‖P.reduce a x‖ ≤ P.S.scale a * ‖x‖ := by
  rw [reduce,P.norm_act]
  exact mul_le_mul_of_nonneg_left ((peakSpace T).norm_orthogonalProjection_apply_le x) (P.S.pos _).le

theorem recover (a : G) (x : V) (v : peakSpace T) :
    P.S.scale a * ‖x-P.center a v‖ ≤
      P.S.scale a * ‖x-(peakSpace T).starProjection x‖ + ‖P.reduce a x-v‖ := by
  let W := peakSpace T
  have h := mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub x (W.starProjection x) (P.center a v)) (P.S.pos a).le
  rw [mul_add] at h
  refine h.trans_eq (congrArg (fun r : ℝ => P.S.scale a * ‖x-W.starProjection x‖ + r) ?_)
  have he : P.act a (P.act a⁻¹ v) = v := by rw [← P.act_mul,inv_mul_cancel,P.act_one]
  have hk := P.norm_act a (W.orthogonalProjection x-P.act a⁻¹ v)
  rw [map_sub,he] at hk
  exact hk.symm

theorem transverse {x : ℕ → V} (hx : T.Extremal x) {a : ℕ → G}
    {b : ℝ} (h : ∀ n, P.S.scale (a n)*‖x n‖ ≤ b) :
    Tendsto (fun n => P.S.scale (a n)*‖x n-(peakSpace T).starProjection (x n)‖) atTop (𝓝 0) := by
  have he := (transverse_vanish T hx).const_mul b
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun n => mul_nonneg (P.S.pos _).le (norm_nonneg _))) ?_
  filter_upwards [hx.1.eventually (eventually_gt_atTop 0)] with n hn
  rw [← mul_div_assoc,le_div_iff₀ hn,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)

theorem extract {x : ℕ → V} (hx : T.Extremal x)
    {a : ℕ → G} (ha : Tendsto (fun j => P.C.time (a j)) atTop atTop)
    {l b : ℝ} (hl : 0 < l) (h : ∀ n, l ≤ P.S.scale (a n)*‖x n‖ ∧ P.S.scale (a n)*‖x n‖ ≤ b) :
    ∃ v, P.Peak v ∧ l ≤ ‖v‖ ∧ ‖v‖ ≤ b ∧ ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun j => ‖x (f j)-P.center (a (f j)) v‖) atTop (𝓝 0) := by
  haveI := FiniteDimensional.proper ℝ (peakSpace T)
  let y := fun n => P.reduce (a n) (x n)
  have hy (n) : y n ∈ closedBall (0 : peakSpace T) b :=
    mem_closedBall_zero_iff.mpr ((P.reduce_bound _ _).trans (h n).2)
  obtain ⟨v,hv,f,hf,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hy
  have ha' : Tendsto (fun j => P.C.time (a (f j))) atTop atTop := ha.comp hf.tendsto_atTop
  have hx' : T.Extremal (x ∘ f) := ⟨hx.1.comp hf.tendsto_atTop,hx.2.comp hf.tendsto_atTop⟩
  have hs := ((P.transverse hx (fun n => (h n).2)).comp hf.tendsto_atTop).add
    (tendsto_iff_norm_sub_tendsto_zero.mp ht)
  rw [zero_add] at hs
  have he : Tendsto (fun j => P.S.scale (a (f j))*‖x (f j)-P.center (a (f j)) v‖)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun n => mul_nonneg (P.S.pos _).le (norm_nonneg _)) (fun n => P.recover _ _ _)
  have hlow : l ≤ ‖v‖ := by
    have he' := he.add_const ‖v‖
    rw [zero_add] at he'
    apply ge_of_tendsto he'
    apply Eventually.of_forall
    intro j
    have hm := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (x (f j)) (P.center (a (f j)) v))
      (P.S.pos (a (f j))).le
    rw [mul_add,P.norm_center,mul_inv_cancel_left₀ (P.S.pos _).ne'] at hm
    exact (h (f j)).1.trans hm
  have hne := norm_pos_iff.mp (hl.trans_le hlow)
  exact ⟨v,⟨hne,x ∘ f,a ∘ f,hx',ha',he⟩,hlow,mem_closedBall_zero_iff.mp hv,f,hf,
    P.absolute hne hx' ha' he⟩

theorem first_tick (t : ℝ) (ht : 1 ≤ t) : ∃ n : ℕ, P.S.scale P.step ≤
    P.S.scale (P.step^n)*t ∧ P.S.scale (P.step^n)*t ≤ 1 := by
  classical
  let r := P.S.scale P.step
  have hr : 0 < r := P.S.pos _
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le P.step_lt).mul_const t
  rw [zero_mul] at h
  have hex : ∃ n : ℕ, r^n*t ≤ 1 :=
    (h.eventually (ge_mem_nhds zero_lt_one)).exists
  refine ⟨Nat.find hex,?_,by rw [map_pow]; exact Nat.find_spec hex⟩
  rw [map_pow]
  change r ≤ r^Nat.find hex*t
  cases e : Nat.find hex with
  | zero => rw [pow_zero,one_mul]; exact P.step_lt.le.trans ht
  | succ n =>
    have hn : 1 < r^n*t := lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega))
    rw [pow_succ',mul_assoc]
    exact le_mul_of_one_le_right hr.le hn.le

theorem nonempty {x : ℕ → V} (hx : T.Extremal x) :
    ∃ v, P.Peak v ∧ P.S.scale P.step ≤ ‖v‖ ∧ ‖v‖ ≤ 1 := by
  have hs (n : ℕ) : ∃ j : ℕ, n ≤ j ∧
      (P.S.scale (P.step^n))⁻¹ ≤ ‖x j‖ ∧ 1 ≤ ‖x j‖ := by
    exact ((eventually_ge_atTop n).and ((hx.1.eventually_ge_atTop _).and
      (hx.1.eventually_ge_atTop _))).exists
  choose j hj hj₁ hj₂ using hs
  have hj' := tendsto_atTop_mono hj tendsto_id
  have hx' : T.Extremal (x ∘ j) := ⟨hx.1.comp hj',hx.2.comp hj'⟩
  choose m hm using (fun n => P.first_tick _ (hj₂ n))
  have ha : Tendsto (fun n => P.C.time (P.step^(m n))) atTop atTop := by
    apply tendsto_atTop_mono _ P.step_large
    intro n
    by_contra! hlt
    rw [P.time_step,P.time_step] at hlt
    have hr := P.S.pos P.step
    have hl := (pow_le_pow_of_le_one hr.le P.step_lt.le (show m n+1 ≤ n by omega)).trans_lt
      (show P.S.scale P.step^(m n+1) < P.S.scale P.step^m n by
        rw [pow_succ]
        exact mul_lt_of_lt_one_right (pow_pos hr _) P.step_lt)
    have h₁ := (hm n).2
    have h₂ := hj₁ n
    rw [map_pow] at h₁ h₂
    have hp : 0 < ‖x (j n)‖ := zero_lt_one.trans_le (hj₂ n)
    have hb := (mul_lt_mul_of_pos_right hl hp).trans_le h₁
    rw [mul_comm] at hb
    exact hb.not_ge ((inv_le_iff_one_le_mul₀ (pow_pos hr n)).mp h₂)
  obtain ⟨v,hv,hl,hu,_⟩ := P.extract hx' ha (P.S.pos _) hm
  exact ⟨v,hv,hl,hu⟩

end PeakLink.Presentation
