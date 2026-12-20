import ExposureLength.ModelTwo

/-! Cones with lineality, their support inequalities, and the
common linear part. No regularity beyond closedness is needed
for the separation argument. -/

noncomputable section
namespace TangentChains.Length

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G K : Set E} {x : E}

structure Region (G : Set E) : Prop where
  zero : (0 : E) ∈ G
  add : ∀ ⦃p q : E⦄, p ∈ G → q ∈ G → p + q ∈ G
  scale : ∀ ⦃s : ℝ⦄ ⦃p : E⦄, 0 ≤ s → p ∈ G → s • p ∈ G

def axis (G : Set E) := {p : E | p ∈ G ∧ -p ∈ G}

theorem of_hyp (hc : ConeHyp K) : Region K := ⟨hc.zero,hc.add,hc.scale⟩

theorem Region.convex (h : Region G) : Convex ℝ G :=
  fun _ hx _ hy _ _ ha hb _ => h.add (h.scale ha hx) (h.scale hb hy)

theorem Region.inter (h : Region G) (k : Region K) : Region (G ∩ K) :=
  ⟨⟨h.zero,k.zero⟩,fun _ _ hx hy => ⟨h.add hx.1 hy.1,k.add hx.2 hy.2⟩,
    fun _ _ ht hx => ⟨h.scale ht hx.1,k.scale ht hx.2⟩⟩

theorem Region.restrict (h : Region G) (hg : IsClosed G) (hc : ConeHyp K) :
    ConeHyp (K ∩ G) :=
  let hr := (of_hyp hc).inter h
  ⟨hr.zero,hr.add,hr.scale,hc.closed.inter hg,fun _ hx hy => hc.pointed hx.1 hy.1⟩

theorem Region.close (h : Region G) : Region (closure G) := by
  refine ⟨subset_closure h.zero,?_,?_⟩
  · intro p q hp hq
    have hv (x : E) (hx : x ∈ G) : x+q ∈ closure G := by
      have hm : G ⊆ (fun y => x+y) ⁻¹' closure G :=
        fun _ hy => subset_closure (h.add hx hy)
      exact closure_minimal hm (isClosed_closure.preimage
        (continuous_const.add continuous_id)) hq
    exact closure_minimal (t := (fun x => x+q) ⁻¹' closure G) hv
      (isClosed_closure.preimage (continuous_id.add continuous_const)) hp
  intro t p ht hp
  have hm : G ⊆ (fun x => t • x) ⁻¹' closure G :=
    fun _ hx => subset_closure (h.scale ht hx)
  exact closure_minimal hm (isClosed_closure.preimage
    (continuous_const.smul continuous_id)) hp

theorem Region.separate (h : Region G) (hg : IsClosed G) (hx : x ∉ G) :
    ∃ f ∈ DualPos G, f x < 0 := by
  obtain ⟨f,u,hx',hu⟩ := geometric_hahn_banach_point_closed h.convex hg hx
  have hz : u < 0 := by simpa using hu 0 h.zero
  refine ⟨f.toLinearMap,?_,hx'.trans hz⟩
  intro p hp
  change 0 ≤ f p
  by_contra! hn
  have hh := hu _ (h.scale (div_nonneg_of_nonpos hz.le hn.le) hp)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at hh
  exact hh.false

theorem zero_axis {f : E →ₗ[ℝ] ℝ} (hf : f ∈ DualPos G) (hx : x ∈ axis G) :
    f x = 0 := by
  refine le_antisymm ?_ (hf _ hx.1)
  simpa using hf _ hx.2

theorem Region.axis_iff (h : Region G) (hg : IsClosed G) (hx : x ∈ G) :
    x ∈ axis G ↔ ∀ f ∈ DualPos G, f x = 0 := by
  refine ⟨fun hx' _ hf => zero_axis hf hx',fun he => ⟨hx,?_⟩⟩
  by_contra hn
  obtain ⟨f,hf,hv⟩ := h.separate hg hn
  rw [map_neg,he _ hf,neg_zero] at hv
  exact hv.false

end TangentChains.Length
