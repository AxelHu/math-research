import AnalyticOverlaps.FieldTrace

/-!
# Traces for a sequence of intermediate maps

The compact guard may include any additional fixed region on which
both orientations of every primitive comparison must stay small.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K : Set ℂ} {A B U V : MapSeq}
variable {p q : ℕ → List ι} {T S : ℕ → ℂ} {f g : ℂ → ℂ}

def Tracked (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (A : MapSeq) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Trace Ω φ K ε (A j)

lemma Tracked.composition (ha : Tracked Ω φ A) (hb : Tracked Ω φ B) (ho : IsOpen Ω) :
    Tracked Ω φ (chain A B) := by
  intro K hc hk ε he
  obtain ⟨r, hr, hs⟩ := hc.exists_cthickening_subset_open ho hk
  let δ := min r (ε / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ ε / 2 := min_le_right _ _
  filter_upwards [hb K hc hk δ hδ, ha _ hc.cthickening hs δ hδ] with j hb' ha'
  have he' := hb'.endpoint.2
  have hm : MapsTo (B j) K (cthickening r K) := by
    intro z hz
    apply closedBall_subset_cthickening hz r
    rw [mem_closedBall, dist_eq_norm]
    exact (he' _ hz).trans (min_le_left _ _)
  exact (hb'.mono Subset.rfl (by linarith)).append ha' (self_subset_cthickening K)
    hm he' (by linarith) (by linarith)

structure TracedMotion (Ω : Set ℂ) (φ : ι → ℂ → ℂ)
    (A B : MapSeq) (T : ℕ → ℂ) (f : ℂ → ℂ) : Prop extends Motion Ω A B T f where
  up : Tracked Ω φ A
  down : Tracked Ω φ B

lemma Tangent.eventual_displacement (h : Tangent Ω A T f) (ho : IsOpen Ω)
    (hc : IsCompact K) (hk : K ⊆ Ω) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z ∈ K, ‖A j z - z‖ ≤ ε := by
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
    ((h.identity ho).limit K hc hk)) ε he] with j hj z hz
  rw [← dist_eq_norm, dist_comm]
  exact (hj _ hz).le

theorem Infinitesimal.traced (h : Infinitesimal Ω φ p q A B T f) (ho : IsOpen Ω) :
    TracedMotion Ω φ A B T f := by
  have ht (K : Set ℂ) (hc : IsCompact K) (hk : K ⊆ Ω) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ j in atTop, Trace Ω φ K ε (A j) ∧ Trace Ω φ K ε (B j) := by
    filter_upwards [h.words.equations K hc hk, h.analytic K hc hk,
      h.motion.forward.eventual_displacement ho hc hk he,
      h.motion.backward.eventual_displacement ho hc hk he] with j hj ha he₁ he₂
    have hf : Letter Ω φ K ε (A j) :=
      ⟨p j, q j, B j, h.words.length j, ha.1, ha.2.1, hj.1, hj.2.1, ha.2.2.1, ha.2.2.2,
        hj.2.2.1, hj.2.2.2, he₁, he₂⟩
    have hg : Letter Ω φ K ε (B j) :=
      ⟨q j, p j, A j, (h.words.length j).symm, ha.2.1, ha.1, hj.2.1, hj.1, ha.2.2.2, ha.2.2.1,
        hj.2.2.2, hj.2.2.1, he₂, he₁⟩
    exact ⟨hf.trace hk he.le, hg.trace hk he.le⟩
  exact ⟨h.motion, fun K hc hk ε he => (ht K hc hk ε he).mono fun _ hj => hj.1,
    fun K hc hk ε he => (ht K hc hk ε he).mono fun _ hj => hj.2⟩

/-- The four-step bracket works with unrelated real scales. Each
finite trace includes the intermediate moves of its constituents. -/
theorem TracedMotion.lie (ha : TracedMotion Ω φ A U T f)
    (hb : TracedMotion Ω φ B V S g) (ho : IsOpen Ω) :
    TracedMotion Ω φ (commutator A B U V) (commutator B A V U)
      (fun j => T j * S j) (bracket f g) :=
  ⟨ha.toMotion.lie hb.toMotion ho,
    (hb.down.composition ha.down ho).composition (hb.up.composition ha.up ho) ho,
    (ha.down.composition hb.down ho).composition (ha.up.composition hb.up ho) ho⟩

end AnalyticOverlaps.Field
