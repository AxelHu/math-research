import AnalyticOverlaps.FieldJoint

/-!
# Tangent sequences on an open set

The normalized displacements need only converge on compact sets.
Analyticity of the limit is then automatic.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

def velocity (A : MapSeq) (T : ℕ → ℂ) (j : ℕ) (z : ℂ) :=
  (A j z - z) / T j

structure Tangent (Ω : Set ℂ) (A : MapSeq) (T : ℕ → ℂ) (f : ℂ → ℂ) : Prop where
  small : Tendsto T atTop (𝓝 0)
  nonzero : ∀ᶠ j : ℕ in atTop, T j ≠ 0
  analytic : LocalAnalytic Ω A
  first : LocalLimit Ω (velocity A T) f

variable {Ω K : Set ℂ} {A B : MapSeq} {T : ℕ → ℂ} {f : ℂ → ℂ}

lemma LocalLimit.analytic (h : LocalLimit Ω A f) (ho : IsOpen Ω)
    (he : LocalAnalytic Ω A) : AnalyticOnNhd ℂ f Ω := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let K := closedBall x (r / 2)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hk : K ⊆ Ω := (closedBall_subset_ball (by linarith : r / 2 < r)).trans hsub
  have ht := (h.locally ho).mono (ball_subset_closedBall.trans hk)
  have hd : ∀ᶠ j : ℕ in atTop, DifferentiableOn ℂ (A j) (ball x (r / 2)) :=
    (he K hc hk).mono fun _ hj => hj.differentiableOn.mono ball_subset_closedBall
  exact ((ht.differentiableOn hd isOpen_ball).analyticOnNhd isOpen_ball) x
    (mem_ball_self (by positivity))

lemma Tangent.normalized (h : Tangent Ω A T f) (ho : IsOpen Ω) :
    AnalyticLimit Ω (velocity A T) f := by
  have hd : LocalAnalytic Ω (velocity A T) := by
    intro K hc hk
    filter_upwards [h.analytic K hc hk] with j hj
    rw [show velocity A T j = (fun z => (A j z - z) * (T j)⁻¹) by
      funext z; exact div_eq_mul_inv _ _]
    exact (hj.sub analyticOnNhd_id).mul analyticOnNhd_const
  exact ⟨h.first.analytic ho hd, hd, h.first⟩

lemma Tangent.identity (h : Tangent Ω A T f) (ho : IsOpen Ω) :
    AnalyticLimit Ω A id := by
  refine ⟨analyticOnNhd_id, h.analytic, localLimit_of_joint ho analyticOnNhd_id ?_⟩
  intro x hx
  have ht : Tendsto (fun p : ℕ × ℂ => T p.1) (moving x) (𝓝 0) :=
    h.small.comp tendsto_fst
  have hv := (h.normalized ho).joint ho hx
  have hs : Tendsto (fun p : ℕ × ℂ => p.2 + T p.1 * velocity A T p.1 p.2)
      (moving x) (𝓝 (id x)) := by
    simpa only [zero_mul, add_zero, id_eq] using
      (show Tendsto Prod.snd (moving x) (𝓝 x) from tendsto_snd).add (ht.mul hv)
  refine hs.congr' ?_
  filter_upwards [(show Tendsto Prod.fst (moving x) atTop from tendsto_fst).eventually h.nonzero]
    with p hp
  rw [velocity, mul_div_cancel₀ _ hp, add_sub_cancel]

def LocalInverse (Ω : Set ℂ) (B A : MapSeq) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ᶠ j : ℕ in atTop, Set.LeftInvOn (B j) (A j) K

structure Motion (Ω : Set ℂ) (A B : MapSeq) (T : ℕ → ℂ) (f : ℂ → ℂ) : Prop where
  forward : Tangent Ω A T f
  backward : Tangent Ω B (fun j => -T j) f
  left : LocalInverse Ω B A
  right : LocalInverse Ω A B
  real : ∀ᶠ j : ℕ in atTop, (T j).im = 0

lemma Infinitesimal.motion {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
    (h : Infinitesimal Ω φ p q A B T f) : Motion Ω A B T f := by
  refine ⟨⟨h.small, h.signed.mono (fun _ hj => hj.1), ?_, h.forward⟩,
    ⟨by simpa only [neg_zero] using h.small.neg,
      h.signed.mono (fun _ hj => neg_ne_zero.mpr hj.1), ?_, h.backward⟩,
    ?_, ?_, h.signed.mono (fun _ hj => hj.2)⟩
  · exact fun K hc hk => (h.analytic K hc hk).mono fun _ hj => hj.1
  · exact fun K hc hk => (h.analytic K hc hk).mono fun _ hj => hj.2.1
  · exact fun K hc hk => (h.analytic K hc hk).mono fun _ hj => hj.2.2.1
  · exact fun K hc hk => (h.analytic K hc hk).mono fun _ hj => hj.2.2.2

end AnalyticOverlaps.Field
