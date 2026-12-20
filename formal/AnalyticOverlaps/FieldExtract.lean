import AnalyticOverlaps.FieldFinite
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Passing from finite tests to one sequence on the whole open set
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K : Set ℂ}
variable {A B : MapSeq} {f : ℂ → ℂ} {τ ε : ℕ → ℝ}

lemma exhaustion (ho : IsOpen Ω) :
    ∃ E : ℕ → Set ℂ, (∀ j, IsCompact (E j) ∧ E j ⊆ Ω) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ᶠ j in atTop, K ⊆ E j := by
  letI : LocallyCompactSpace Ω := ho.locallyCompactSpace
  let e := CompactExhaustion.choice Ω
  refine ⟨fun j => Subtype.val '' e j, ?_, ?_⟩
  · intro j
    exact ⟨(e.isCompact j).image continuous_subtype_val, image_subset_iff.mpr
      fun z _ => z.property⟩
  intro K hc hk
  have hsub : K ⊆ range (Subtype.val : Ω → ℂ) := by simpa using hk
  have he : IsCompact ((Subtype.val : Ω → ℂ) ⁻¹' K) := by
    rwa [Subtype.isCompact_iff, image_preimage_eq_of_subset hsub]
  obtain ⟨i, hi⟩ := e.exists_superset_of_isCompact he
  filter_upwards [eventually_ge_atTop i] with j hj x hx
  exact ⟨⟨x, hk hx⟩, e.subset hj (hi hx), rfl⟩

structure Exhausted (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (A B : MapSeq)
    (τ ε : ℕ → ℝ) (f : ℂ → ℂ) : Prop where
  tends : Tendsto ε atTop (𝓝 0)
  pos : ∀ j, 0 < τ j
  upper : ∀ j, τ j ≤ ε j
  test : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ᶠ j : ℕ in atTop,
    Trial Ω φ K (ε j) (τ j) f (A j) (B j)

lemma Available.extract (h : Available Ω φ f) (ho : IsOpen Ω) :
    ∃ A B τ ε, Exhausted Ω φ A B τ ε f := by
  obtain ⟨E, he, hall⟩ := exhaustion ho
  let u := fun j : ℕ => (1 / 2 : ℝ) ^ j
  choose τ A B ht hj using
    fun j => h (E j) (he j).1 (he j).2 (u j) (by unfold u; positivity)
  refine ⟨A, B, τ, u,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    fun j => (hj j).positive, ht, ?_⟩
  intro K hc hk
  exact (hall K hc hk).mono fun j hsub => (hj j).mono hsub le_rfl

lemma Exhausted.traced (h : Exhausted Ω φ A B τ ε f) :
    TracedMotion Ω φ A B (fun j => (τ j : ℂ)) f := by
  have ht : Tendsto τ atTop (𝓝 0) := squeeze_zero (fun j => (h.pos j).le) h.upper h.tends
  have hu : Tendsto (fun j => (τ j : ℂ)) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp ht
  have hn (j : ℕ) : (τ j : ℂ) ≠ 0 := by exact_mod_cast (h.pos j).ne'
  refine ⟨⟨⟨hu, Eventually.of_forall hn, ?_, ?_⟩,
    ⟨by simpa only [neg_zero] using hu.neg, Eventually.of_forall (fun j => neg_ne_zero.mpr (hn j)),
      ?_, ?_⟩, ?_, ?_, Eventually.of_forall fun j => Complex.ofReal_im _⟩, ?_, ?_⟩
  · exact fun K hc hk => (h.test K hc hk).mono fun _ hj => hj.up.analytic
  · intro K hc hk
    rw [Metric.tendstoUniformlyOn_iff]
    intro u hu'
    filter_upwards [h.test K hc hk, h.tends.eventually (gt_mem_nhds hu')] with j hj he z hz
    rw [dist_comm, dist_eq_norm, velocity]
    apply lt_of_le_of_lt _ he
    rw [relative_iff (hn j), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.pos j)]
    exact hj.up.estimate _ hz
  · exact fun K hc hk => (h.test K hc hk).mono fun _ hj => hj.down.analytic
  · intro K hc hk
    rw [Metric.tendstoUniformlyOn_iff]
    intro u hu'
    filter_upwards [h.test K hc hk, h.tends.eventually (gt_mem_nhds hu')] with j hj he z hz
    rw [dist_comm, dist_eq_norm, velocity]
    apply lt_of_le_of_lt _ he
    rw [relative_iff (neg_ne_zero.mpr (hn j)), norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (h.pos j), neg_mul, ← mul_neg]
    exact hj.down.estimate _ hz
  · exact fun K hc hk => (h.test K hc hk).mono fun _ hj => hj.left
  · exact fun K hc hk => (h.test K hc hk).mono fun _ hj => hj.right
  · intro K hc hk u hu'
    filter_upwards [h.test K hc hk, h.tends.eventually (gt_mem_nhds hu')] with j hj he
    exact hj.up.trace.mono Subset.rfl he.le
  · intro K hc hk u hu'
    filter_upwards [h.test K hc hk, h.tends.eventually (gt_mem_nhds hu')] with j hj he
    exact hj.down.trace.mono Subset.rfl he.le

theorem Available.traced (h : Available Ω φ f) (ho : IsOpen Ω) :
    ∃ A B T, TracedMotion Ω φ A B T f := by
  obtain ⟨A, B, τ, _, he⟩ := h.extract ho
  exact ⟨A, B, fun j => (τ j : ℂ), he.traced⟩

theorem Available.analytic (h : Available Ω φ f) (ho : IsOpen Ω) : AnalyticOnNhd ℂ f Ω := by
  obtain ⟨_, _, _, ht⟩ := h.traced ho
  exact (ht.forward.normalized ho).analytic

theorem Available.lie {g : ℂ → ℂ} (hf : Available Ω φ f)
    (hg : Available Ω φ g) (ho : IsOpen Ω) : Available Ω φ (bracket f g) := by
  obtain ⟨_, _, _, ha⟩ := hf.traced ho
  obtain ⟨_, _, _, hb⟩ := hg.traced ho
  exact (ha.lie hb ho).available

end AnalyticOverlaps.Field
