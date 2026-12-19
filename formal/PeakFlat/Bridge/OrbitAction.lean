import PeakFlat.Bridge.OrbitSpan
import PeakFlat.Bridge.SimilarityGroup

/-! Turning separation at one vector into separation in operator norm.
The alphabet is represented on the primal space, so positive words
act in reverse order on frequency vectors. -/

noncomputable section
namespace PeakBridge.PeakSystem
open PeakFlat.ScaledSimilarityClosure
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I G V : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (T : PeakSystem I V) (W : Submodule ℝ V) (S : ScaledAction G W)

theorem lift_positive (g : I → G)
    (hrep : ∀ i, ∀ x : W, ((S.rep (g i)).adjoint x : V) = T.L i x)
    {a : G} (ha : a ∈ Submonoid.closure (Set.range g)) :
    ∃ f ∈ T.positive, ∀ x : W, ((S.rep a).adjoint x : V) = f x := by
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact ⟨_,Submonoid.subset_closure ⟨i,rfl⟩,hrep i⟩
  | one =>
    refine ⟨1,T.positive.one_mem,fun x => ?_⟩
    rw [map_one,ContinuousLinearMap.one_def,ContinuousLinearMap.adjoint_id]
    rfl
  | mul a b _ _ ha hb =>
    obtain ⟨f,hf,hfa⟩ := ha
    obtain ⟨k,hk,hkb⟩ := hb
    refine ⟨k*f,T.positive.mul_mem hk hf,fun x => ?_⟩
    rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply,hkb,hfa]
    rfl

theorem agree_on_orbit {u : V} {B : ℝ} (hB : 0 < B) (hsep : T.Separated u B)
    {a b : G} (hR : adjointRatio (S.rep a) (S.scale a)) (hn : S.Near B a b)
    {f k : V →L[ℝ] V} (hf : f ∈ T.positive) (hk : k ∈ T.positive)
    (ha : ∀ x : W, ((S.rep a).adjoint x : V) = f x)
    (hb : ∀ x : W, ((S.rep b).adjoint x : V) = k x)
    (x : W) (hx : (x:V) ∈ T.orbit u) : f x = k x := by
  by_contra he
  have px : 0 < ‖x‖ := norm_pos_iff.mpr (by
    intro hz
    subst x
    simp at he)
  have hm : ‖f x‖ ≤ B*‖f x-k x‖ := by
    obtain ⟨l,hl,hlx⟩ := hx
    rw [← hlx] at he ⊢
    exact hsep (f*l) (T.positive.mul_mem hf hl) (k*l) (T.positive.mul_mem hk hl) he
  have hnorm : ‖f x‖ = S.scale a*‖x‖ := by rw [← ha,← Submodule.coe_norm,hR]
  have hdiff : ‖f x-k x‖ ≤ ‖S.rep a-S.rep b‖*‖x‖ := by
    have h := ((S.rep a-S.rep b).adjoint.le_opNorm x)
    rw [ContinuousLinearMap.adjoint.norm_map,map_sub,ContinuousLinearMap.sub_apply] at h
    rw [← ha,← hb,← Submodule.coe_sub,← Submodule.coe_norm]
    exact h
  rw [hnorm] at hm
  have ht := hm.trans (mul_le_mul_of_nonneg_left hdiff hB.le)
  rw [← mul_assoc] at ht
  exact (mul_lt_mul_of_pos_right hn px).not_ge ht

theorem positive_maps_separated {u : V} (hW : W = T.orbitSpan u)
    {B : ℝ} (hB : 0 < B) (hsep : T.Separated u B)
    (hinj : Function.Injective S.rep) (hR : ∀ a, adjointRatio (S.rep a) (S.scale a))
    (g : I → G) (hrep : ∀ i, ∀ x : W, ((S.rep (g i)).adjoint x : V)=T.L i x)
    (a : G) (ha : a ∈ Submonoid.closure (Set.range g))
    (b : G) (hb : b ∈ Submonoid.closure (Set.range g)) (hn : S.Near B a b) : a=b := by
  obtain ⟨f,hf,hfa⟩ := T.lift_positive W S g hrep ha
  obtain ⟨k,hk,hkb⟩ := T.lift_positive W S g hrep hb
  apply hinj
  apply ContinuousLinearMap.adjoint.injective
  ext x
  rw [hfa,hkb]
  have hx : (x:V) ∈ Submodule.span ℝ (T.orbit u) := by
    change (x:V) ∈ T.orbitSpan u
    exact (congrArg (fun Y : Submodule ℝ V => (x:V) ∈ Y) hW).mp x.property
  generalize (x : V) = z at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz =>
    have hzW : z ∈ W := by rw [hW]; exact Submodule.subset_span hz
    exact T.agree_on_orbit W S hB hsep (hR a) hn hf hk hfa hkb ⟨z,hzW⟩ hz
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,hx]

theorem all_maps_separated {u : V} (hW : W = T.orbitSpan u)
    {B : ℝ} (hB : 0 < B) (hsep : T.Separated u B) (hinj : Function.Injective S.rep)
    (hR : ∀ a, adjointRatio (S.rep a) (S.scale a))
    (g : I → G) (hgen : Subgroup.closure (Set.range g)=⊤)
    (hrep : ∀ i, ∀ x : W, ((S.rep (g i)).adjoint x : V)=T.L i x) :
    ∀ a b, S.Near B a b → a=b := by
  have htop : Subgroup.closure (Submonoid.closure (Set.range g) : Set G)=⊤ :=
    top_unique (hgen.ge.trans (Subgroup.closure_mono Submonoid.subset_closure))
  exact S.group_separated _ htop hB (T.positive_maps_separated W S hW hB hsep hinj hR g hrep)

end PeakBridge.PeakSystem
