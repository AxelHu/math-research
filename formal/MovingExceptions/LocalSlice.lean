import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions

/-! A coordinate slice detects every analytic function whose derivative
annihilates the fibres of a submersion. The inverse chart below has
identity derivative, even if the target has dimension zero. -/
namespace MovingExceptions

open Filter Topology Metric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem constant_along (g : X → ℝ) (L : X →L[ℝ] Y) (U : Set X) (hc : Convex ℝ U)
    (h : ∀ z ∈ U, DifferentiableAt ℝ g z ∧ ∀ v, L v = 0 → fderiv ℝ g z v = 0)
    {u w : X} (hu : u ∈ U) (hw : w ∈ U) (he : L u = L w) : g u = g w := by
  let γ (t : ℝ) := t • (w-u) + u
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt (g ∘ γ) 0 t := by
    have hm : γ t ∈ U := by
      apply hc.segment_subset hu hw
      rw [segment_eq_image]
      exact ⟨t,ht,by simp [γ,sub_smul,smul_sub]; abel⟩
    have hγ : HasDerivAt γ (w-u) t := by
      simpa [γ] using ((hasDerivAt_id' t).smul_const (w-u)).add_const u
    obtain ⟨hd,hz⟩ := h _ hm
    have hb := hd.hasFDerivAt.comp_hasDerivAt t hγ
    rwa [hz _ (by rw [map_sub,he,sub_self])] at hb
  have hh := (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := g ∘ γ) (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      simp)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [γ] using hh

variable [CompleteSpace X] [CompleteSpace Y]

theorem slice_zero (F : X → Y) (f : X → ℝ) (a : X)
    (hF : AnalyticOnNhd ℝ F Set.univ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (S : Y →L[ℝ] X) (hs : ∀ y, fderiv ℝ F a (S y) = y)
    (hk : ∀ᶠ x in 𝓝 a, ∀ v, fderiv ℝ F x v = 0 → fderiv ℝ f x v = 0)
    (hz : ∀ y, f (a + S y) = 0) : f = 0 := by
  let L := fderiv ℝ F a
  let B (x : X) := x + S (F x - L x)
  have hb : ContDiffAt ℝ 1 B a :=
    contDiffAt_id.add (S.contDiff.contDiffAt.comp a
      ((hF a trivial).contDiffAt.sub L.contDiff.contDiffAt))
  have hd : HasFDerivAt B (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) a := by
    have hr := (hasFDerivAt_id (𝕜 := ℝ) a).add
      (S.hasFDerivAt.comp a ((hF a trivial).hasStrictFDerivAt.hasFDerivAt.sub L.hasFDerivAt))
    rw [show fderiv ℝ F a - L = 0 from sub_self L, ContinuousLinearMap.comp_zero,add_zero] at hr
    exact hr
  have hi := hb.hasStrictFDerivAt' hd one_ne_zero
  let ψ := hb.localInverse hd one_ne_zero
  have hψ : ∀ᶠ z in 𝓝 (B a), DifferentiableAt ℝ ψ z := by
    filter_upwards [(hb.to_localInverse hd one_ne_zero).eventually (by simp)] with z h
    exact h.differentiableAt one_ne_zero
  have hr : ∀ᶠ z in 𝓝 (B a), B (ψ z) = z := hi.eventually_right_inverse
  have he : F ∘ ψ =ᶠ[𝓝 (B a)] L := by
    filter_upwards [hr] with z h
    calc
      _ = L (B (ψ z)) := by simp [B,map_add,show ∀ y, L (S y) = y from hs]
      _ = _ := congrArg L h
  let g := f ∘ ψ
  have hm : ∀ᶠ z in 𝓝 (B a),
      DifferentiableAt ℝ g z ∧ ∀ v, L v = 0 → fderiv ℝ g z v = 0 := by
    filter_upwards [hψ,he.eventuallyEq_nhds,hi.localInverse_tendsto.eventually hk] with z hz he' hv
    have hdF := (hF (ψ z) trivial).differentiableAt
    have hdf := (hf (ψ z) trivial).differentiableAt
    refine ⟨hdf.comp z hz,fun v hv' => ?_⟩
    unfold g
    rw [fderiv_comp z hdf hz,ContinuousLinearMap.comp_apply]
    apply hv
    have eq := he'.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z hdF hz,L.hasFDerivAt.fderiv] at eq
    exact (congrArg (fun M : X →L[ℝ] Y => M v) eq).trans hv'
  obtain ⟨ε,hε,hu⟩ := Metric.eventually_nhds_iff.mp hm
  let w (x : X) := a + S (F x - L a)
  have hw : Tendsto w (𝓝 a) (𝓝 (B a)) :=
    ((continuousAt_const (y := a)).add (S.continuous.continuousAt.comp
      ((hF a trivial).continuousAt.sub (continuousAt_const (y := L a))))).tendsto
  have hl : ∀ᶠ x in 𝓝 a, ψ (B x) = x := hi.eventually_left_inverse
  have hz' : f =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [hl,hw.eventually hr,hw.eventually (ball_mem_nhds _ hε),
      hb.continuousAt.tendsto.eventually (ball_mem_nhds _ hε)] with x hx hew hmw hmb
    have heq : L (B x) = L (w x) := by simp [B,w,show ∀ y, L (S y) = y from hs]
    have hplane : ∃ y, ψ (w x) = a + S y := by
      refine ⟨F x - L a - (F (ψ (w x)) - L (ψ (w x))),?_⟩
      rw [map_sub,← add_sub_assoc]
      exact eq_sub_of_add_eq hew
    obtain ⟨y,hy⟩ := hplane
    have hconst := constant_along g L (ball (B a) ε) (convex_ball _ _)
      (fun _ hz => hu hz) hmb hmw heq
    simpa only [g,Function.comp_apply,hx,hy,hz] using hconst
  exact funext fun x => hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (Set.mem_univ a) hz' (Set.mem_univ x)

end MovingExceptions
