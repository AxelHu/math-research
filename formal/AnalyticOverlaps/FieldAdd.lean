import AnalyticOverlaps.FieldSync
import AnalyticOverlaps.FieldScalar

/-!
# Closure under sums of realizable fields

The two schedules are chosen at the same requested time. The reverse
trace uses the opposite order. The two compact neighborhoods and the
two continuity estimates are allowed to differ.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K L L' : Set ℂ}
variable {δ ε r M r' M' t : ℝ} {f g A B C D : ℂ → ℂ}

lemma Side.sum (ha : Side Ω φ L δ t f A) (hb : Side Ω φ L' δ t g B)
    (ht : 0 < t) (he : 0 < ε) (hk : K ⊆ L)
    (hg : Buffer Ω K L' g r M (ε / 4)) (hd : δ ≤ ε / 4) (hs : δ ≤ r) :
    Side Ω φ K ε t (f + g) (B ∘ A) := by
  have hdist (x : ℂ) (hx : x ∈ K) := ha.trace.endpoint.2 _ (hk hx)
  have hm : MapsTo A K L' := fun x hx => (hg.near _ hx _ ((hdist x hx).trans hs)).1
  refine ⟨hb.analytic.comp (ha.analytic.mono hk) hm, ?_, ?_⟩
  · exact (ha.trace.mono hk (by linarith)).append hb.trace hg.inner hm hdist
      (by linarith) (by linarith)
  intro x hx
  have hv := hb.frozen ht hd hg hx ((hdist x hx).trans hs)
  rw [comp_apply, Pi.add_apply, show B (A x) - x - (t : ℂ) * (f x + g x) =
    (A x - x - t * f x) + (B (A x) - A x - t * g x) by ring]
  exact (norm_add_le _ _).trans
    ((add_le_add (ha.estimate _ (hk hx)) hv).trans (by nlinarith))

lemma Trial.sum (hf : Trial Ω φ L δ t f A B) (hg : Trial Ω φ L' δ t g C D)
    (bf : Buffer Ω K L f r M (ε / 4)) (bg : Buffer Ω K L' g r' M' (ε / 4))
    (he : 0 < ε) (hd : δ ≤ ε / 4) (hs : δ ≤ r) (hs' : δ ≤ r') :
    Trial Ω φ K ε t (f + g) (C ∘ A) (B ∘ D) := by
  have hm : MapsTo A K L' := fun x hx =>
    (bg.near x hx _ ((hf.up.trace.endpoint.2 _ (bf.inner hx)).trans hs')).1
  have hm' : MapsTo D K L := fun x hx =>
    (bf.near x hx _ ((hg.down.trace.endpoint.2 _ (bg.inner hx)).trans hs)).1
  refine ⟨hf.positive, hf.up.sum hg.up hf.positive he bf.inner bg hd hs', ?_, ?_, ?_⟩
  · rw [show -(f + g) = -g + -f by abel]
    exact hg.down.sum hf.down hf.positive he bg.inner bf.negative hd hs
  · intro z hz
    rw [comp_apply, comp_apply, hg.left (hm hz), hf.left (bf.inner hz)]
  · intro z hz
    rw [comp_apply, comp_apply, hf.right (hm' hz), hg.right (bg.inner hz)]

theorem Available.sum (hf : Available Ω φ f) (hg : Available Ω φ g)
    (ho : IsOpen Ω) : Available Ω φ (f + g) := by
  intro K hc hk ε he
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨L, r, M, bf⟩ := hf.buffer ho hc hk he'
  obtain ⟨L', r', M', bg⟩ := hg.buffer ho hc hk he'
  let δ := min (ε / 4) (min r r')
  have hp : 0 < δ := lt_min he' (lt_min bf.radius bg.radius)
  obtain ⟨u, hu, hf'⟩ := hf.synchronize ho bf.compact bf.outer hp
  obtain ⟨v, hv, hg'⟩ := hg.synchronize ho bg.compact bg.outer hp
  let t := min ε (min u v)
  have ht : 0 < t := lt_min he (lt_min hu hv)
  obtain ⟨A, B, hA⟩ := hf' t ht (min_le_of_right_le (min_le_left _ _))
  obtain ⟨C, D, hB⟩ := hg' t ht (min_le_of_right_le (min_le_right _ _))
  exact ⟨t, C ∘ A, B ∘ D, min_le_left _ _, hA.sum hB bf bg he (min_le_left _ _)
    (min_le_of_right_le (min_le_left _ _)) (min_le_of_right_le (min_le_right _ _))⟩

def attainable (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (ho : IsOpen Ω) : Space where
  carrier := {f | Available Ω φ f}
  zero_mem' := available_zero _ _
  add_mem' := fun hf hg => Available.sum hf hg ho
  smul_mem' := fun c _ hf => Available.scale hf c

theorem captures_attainable (ho : IsOpen Ω) : Captures Ω φ (attainable Ω φ ho) where
  contains h := (h.traced ho).available
  closed := fun _ _ hf hh => available_closed hf hh
  bracket_mem := fun hf hg => Available.lie hf hg ho

end AnalyticOverlaps.Field
