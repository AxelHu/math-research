import AnalyticOverlaps.FieldAll

/-!
# Moving points and convergence on compact subsets

The product filter lets the base point vary while the index tends to
infinity. This avoids choosing a scale relation between two sequences
of comparisons.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

abbrev moving (x : ℂ) := (atTop : Filter ℕ) ×ˢ 𝓝 x

def LocalLimit (Ω : Set ℂ) (F : MapSeq) (f : ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → TendstoUniformlyOn F f atTop K

def LocalAnalytic (Ω : Set ℂ) (F : MapSeq) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) K

structure AnalyticLimit (Ω : Set ℂ) (F : MapSeq) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f Ω
  eventually : LocalAnalytic Ω F
  limit : LocalLimit Ω F f

variable {Ω K : Set ℂ} {F G : MapSeq} {f : ℂ → ℂ} {x : ℂ}

lemma LocalLimit.locally (h : LocalLimit Ω F f) (ho : IsOpen Ω) :
    TendstoLocallyUniformlyOn F f atTop Ω := by
  apply ((tendstoLocallyUniformlyOn_TFAE F f atTop ho).out 0 1).mpr
  exact fun K hk hc => h K hc hk

lemma AnalyticLimit.joint (h : AnalyticLimit Ω F f) (ho : IsOpen Ω) (hx : x ∈ Ω) :
    Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (moving x) (𝓝 (f x)) := by
  have hu := ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp (h.limit.locally ho) x hx
  have ht : Tendsto (fun p : ℕ × ℂ => f p.2) (moving x) (𝓝 (f x)) :=
    (h.analytic _ hx).continuousAt.tendsto.comp tendsto_snd
  exact ht.congr_uniformity hu

lemma localLimit_of_joint (ho : IsOpen Ω) (hf : AnalyticOnNhd ℂ f Ω)
    (h : ∀ x ∈ Ω, Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (moving x) (𝓝 (f x))) :
    LocalLimit Ω F f := by
  have hu : TendstoLocallyUniformlyOn F f atTop Ω := by
    rw [ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have ht : Tendsto (fun p : ℕ × ℂ => f p.2) (moving x) (𝓝 (f x)) :=
      (hf _ hx).continuousAt.tendsto.comp tendsto_snd
    exact (ht.prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity _)
  intro K hc hk
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp (hu.mono hk)

lemma LocalLimit.near (h : LocalLimit Ω F id) (ho : IsOpen Ω) (hc : IsCompact K)
    (hk : K ⊆ Ω) : ∃ L : Set ℂ, IsCompact L ∧ L ⊆ Ω ∧ ∀ᶠ j : ℕ in atTop, MapsTo (F j) K L := by
  obtain ⟨r, hr, hsub⟩ := hc.exists_cthickening_subset_open ho hk
  refine ⟨cthickening r K, hc.cthickening, hsub, ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (h K hc hk)) r hr] with j hj z hz
  exact closedBall_subset_cthickening hz r
    (mem_closedBall.mpr ((dist_comm _ _).trans_le (hj z hz).le))

lemma AnalyticLimit.compose_id (hf : AnalyticLimit Ω F id) (hg : AnalyticLimit Ω G id)
    (ho : IsOpen Ω) : AnalyticLimit Ω (fun j => F j ∘ G j) id := by
  refine ⟨analyticOnNhd_id, ?_, localLimit_of_joint ho analyticOnNhd_id ?_⟩
  · intro K hc hk
    obtain ⟨L, hL, hl, hm⟩ := hg.limit.near ho hc hk
    filter_upwards [hf.eventually L hL hl, hg.eventually K hc hk, hm] with j hj hj' hm'
    exact hj.comp hj' hm'
  · intro x hx
    exact (hf.joint ho hx).comp (tendsto_fst.prodMk (hg.joint ho hx))

end AnalyticOverlaps.Field
