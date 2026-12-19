import PeakCoeff.Link.NearPeak

/-! A peak seen along any subsequence of scales is seen at every
sufficiently deep scale, with any locally permissible rotation.
The defining error is relative; transfer yields an absolute approximation. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G)

def center (g : G) (v : peakSpace T) : V := P.act g⁻¹ v

theorem scale_inv (g : G) : P.S.scale g⁻¹=(P.S.scale g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul,inv_mul_cancel,map_one])

theorem norm_center (g : G) (v : peakSpace T) :
    ‖P.center g v‖ = (P.S.scale g)⁻¹*‖v‖ := by
  unfold center
  rw [← Submodule.coe_norm,P.norm_act,P.scale_inv]

theorem time_step (n : ℕ) : P.C.time (P.step^n)=n := by
  rw [P.C.time_pow,P.step_time,mul_one]

theorem step_large : Tendsto (fun n : ℕ => P.C.time (P.step^n)) atTop atTop := by
  simp only [P.time_step]
  exact tendsto_natCast_atTop_atTop

theorem small {a : ℕ → G} (ha : Tendsto (fun n => P.C.time (a n)) atTop atTop) :
    Tendsto (fun n => P.S.scale (a n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall (fun n => h.trans (P.S.pos _)),fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (P.S.pos _).le P.step_lt).eventually_lt_const hε).exists
  filter_upwards [ha.eventually (eventually_ge_atTop (P.C.time (P.step^m)))] with n hn
  apply (P.antitone _ _ hn).trans_lt
  rw [map_pow]
  exact hm

theorem center_large {a : ℕ → G} (ha : Tendsto (fun n => P.C.time (a n)) atTop atTop)
    {v : peakSpace T} (hv : v ≠ 0) :
    Tendsto (fun n => ‖P.center (a n) v‖) atTop atTop := by
  have hs : Tendsto (fun n => P.S.scale (a n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.small ha,Eventually.of_forall (fun n => P.S.pos _)⟩
  simp only [P.norm_center]
  exact hs.inv_tendsto_nhdsGT_zero.atTop_mul_const (norm_pos_iff.mpr hv)

def Peak (v : peakSpace T) : Prop :=
  v ≠ 0 ∧ ∃ (x : ℕ → V) (a : ℕ → G), T.Extremal x ∧
    Tendsto (fun j => P.C.time (a j)) atTop atTop ∧
    Tendsto (fun j => P.S.scale (a j)*‖x j-P.center (a j) v‖) atTop (𝓝 0)

theorem move_center {a b : G} {f : V →L[ℝ] V} (hf : P.Lift (a*b⁻¹) f)
    (v : peakSpace T) (x : V) :
    ‖f x-P.center b v‖ = (P.S.scale b)⁻¹*(P.S.scale a*‖x-P.center a v‖) := by
  have he : f (P.center a v)=P.center b v := by
    unfold center
    rw [hf.agrees,← P.act_mul,inv_mul_cancel_left]
  rw [← he,← map_sub,hf.norm,map_mul,P.scale_inv]
  ring

theorem universal_peak {v : peakSpace T} (hv : P.Peak v)
    {b : ℕ → G} (hb : Tendsto (fun n => P.C.time (b n)) atTop atTop) :
    T.Extremal (fun n => P.center (b n) v) := by
  obtain ⟨hv,x,a,hx,ha,he⟩ := hv
  obtain ⟨D,U,hu,hp,h⟩ := P.corrected
  have hsel (n : ℕ) : ∃ j : ℕ, n ≤ j ∧ (D:ℤ) ≤ P.C.time (a j*(b n)⁻¹) ∧
      P.S.scale (a j)*‖x j-P.center (a j) v‖ < P.S.scale (b n)*P.S.scale (b n) := by
    apply Eventually.exists (f:=atTop)
    filter_upwards [eventually_ge_atTop n,
      ha.eventually (eventually_ge_atTop ((D:ℤ)+P.C.time (b n))),
      he.eventually_lt_const (mul_pos (P.S.pos (b n)) (P.S.pos _))] with j hj ht hs
    refine ⟨hj,?_,hs⟩
    rw [P.C.time_mul,P.C.time_inv]
    omega
  choose j hj ht hs using hsel
  have hj' := tendsto_atTop_mono hj tendsto_id
  have hx' : T.Extremal (x ∘ j) := ⟨hx.1.comp hj',hx.2.comp hj'⟩
  choose f k hk hm hL using (fun n => h _ (ht n) (x (j n)))
  apply transfer T hx' (P.center_large hb hv) (z:=fun n => f n (x (j n))) hm hu hp hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (P.small hb)
    (fun n => norm_nonneg _) ?_
  intro n
  change ‖(k n*f n) (x (j n))-P.center (b n) v‖ ≤ P.S.scale (b n)
  rw [P.move_center (hL n)]
  exact (inv_mul_le_iff₀ (P.S.pos _)).mpr (hs n).le

theorem peak_of_center {v : peakSpace T} (hv : v ≠ 0)
    {b : ℕ → G} (hb : Tendsto (fun n => P.C.time (b n)) atTop atTop)
    (h : T.Extremal (fun n => P.center (b n) v)) : P.Peak v := by
  refine ⟨hv,_,b,h,hb,?_⟩
  simp only [sub_self,norm_zero,mul_zero,tendsto_const_nhds]

theorem invariant {v : peakSpace T} (hv : P.Peak v) (g : G) : P.Peak (P.act g v) := by
  have hn : P.act g v ≠ 0 := by
    apply norm_pos_iff.mp
    rw [P.norm_act]
    exact mul_pos (P.S.pos _) (norm_pos_iff.mpr hv.1)
  have ht : Tendsto (fun n : ℕ => P.C.time (P.step^n*g⁻¹)) atTop atTop := by
    simp only [P.C.time_mul]
    exact tendsto_atTop_add_const_right _ _ P.step_large
  apply P.peak_of_center hn P.step_large
  simpa only [center,mul_inv_rev,inv_inv,P.act_mul] using P.universal_peak hv ht

end PeakLink.Presentation
