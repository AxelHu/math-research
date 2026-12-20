import AnalyticOverlaps.FieldCommutator

/-!
# A finite trace of actual local comparisons

For every compact guard set we retain a list of elementary comparisons,
not just a net endpoint. The guard tests both orientations of each
letter. The prefix test covers every intermediate position of every
point of the starting compact set.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K L : Set ℂ} {ε δ η : ℝ}
variable {A B : ℂ → ℂ}

structure Letter (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (K : Set ℂ) (ε : ℝ) (A : ℂ → ℂ) : Prop where
  data : ∃ (p q : List ι) (B : ℂ → ℂ), p.length = q.length ∧
    AnalyticOnNhd ℂ A K ∧ AnalyticOnNhd ℂ B K ∧
    MapsTo A K Ω ∧ MapsTo B K Ω ∧ LeftInvOn B A K ∧ LeftInvOn A B K ∧
    (∀ z ∈ K, word φ p (A z) = word φ q z) ∧
    (∀ z ∈ K, word φ q (B z) = word φ p z) ∧
    (∀ z ∈ K, ‖A z - z‖ ≤ ε) ∧ (∀ z ∈ K, ‖B z - z‖ ≤ ε)

lemma Letter.mono (h : Letter Ω φ L δ A) (hk : K ⊆ L) (hd : δ ≤ ε) :
    Letter Ω φ K ε A := by
  obtain ⟨p, q, B, hl, h₁, h₂, hm, hm', hi, hi', he, he', hu, hu'⟩ := h.data
  exact ⟨p, q, B, hl, h₁.mono hk, h₂.mono hk, hm.mono_left hk, hm'.mono_left hk,
    fun _ hz => hi (hk hz), fun _ hz => hi' (hk hz), fun _ hz => he _ (hk hz),
    fun _ hz => he' _ (hk hz), fun _ hz => (hu _ (hk hz)).trans hd,
    fun _ hz => (hu' _ (hk hz)).trans hd⟩

def run (s : List (ℂ → ℂ)) := word id s

def Trace (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (K : Set ℂ) (ε : ℝ) (A : ℂ → ℂ) : Prop :=
  ∃ s : List (ℂ → ℂ), run s = A ∧ (∀ a ∈ s, Letter Ω φ K ε a) ∧
    ∀ u v : List (ℂ → ℂ), s = u ++ v → MapsTo (run u) K Ω ∧
      ∀ z ∈ K, ‖run u z - z‖ ≤ ε

lemma Trace.endpoint (h : Trace Ω φ K ε A) :
    MapsTo A K Ω ∧ ∀ z ∈ K, ‖A z - z‖ ≤ ε := by
  obtain ⟨s, rfl, _, hs⟩ := h
  exact hs s [] (List.append_nil _).symm

lemma Letter.trace (h : Letter Ω φ K ε A) (hk : K ⊆ Ω) (he : 0 ≤ ε) :
    Trace Ω φ K ε A := by
  refine ⟨[A], rfl, fun a ha => (List.mem_singleton.mp ha).symm ▸ h, ?_⟩
  intro u v huv
  cases u with
  | nil => exact ⟨fun _ hz => hk hz, fun z _ => by simpa [run, word]⟩
  | cons a u =>
    have ha : a = A := (List.cons.inj huv.symm).1
    have hu := (List.cons.inj huv.symm).2
    have hu' := (List.append_eq_nil_iff.mp hu).1
    subst a u
    obtain ⟨_, _, _, _, _, _, hm, _, _, _, _, _, hu, _⟩ := h.data
    exact ⟨hm, hu⟩

lemma Trace.mono (h : Trace Ω φ L δ A) (hk : K ⊆ L) (hd : δ ≤ ε) :
    Trace Ω φ K ε A := by
  obtain ⟨s, hs, ha, hb⟩ := h
  refine ⟨s, hs, fun a hmem => (ha a hmem).mono hk hd, ?_⟩
  intro u v huv
  obtain ⟨hm, hn⟩ := hb u v huv
  exact ⟨hm.mono_left hk, fun _ hz => (hn _ (hk hz)).trans hd⟩

lemma Trace.empty (hk : K ⊆ Ω) (he : 0 ≤ ε) : Trace Ω φ K ε id := by
  refine ⟨[], rfl, by simp, ?_⟩
  intro u v huv
  have hu := (List.append_eq_nil_iff.mp huv.symm).1
  subst u
  exact ⟨fun _ hz => hk hz, fun z _ => by simpa [run, word]⟩

lemma run_append (s t : List (ℂ → ℂ)) : run (s ++ t) = run t ∘ run s :=
  word_append id s t

/-- The interface displacement η can be much smaller than the
intermediate displacements of the first trace. -/
lemma Trace.append (ha : Trace Ω φ K ε A) (hb : Trace Ω φ L δ B)
    (hk : K ⊆ L) (hm : MapsTo A K L) (he : ∀ z ∈ K, ‖A z - z‖ ≤ η)
    (hd : δ ≤ ε) (hs : δ + η ≤ ε) : Trace Ω φ K ε (B ∘ A) := by
  obtain ⟨s, hsa, h₁, h₂⟩ := ha
  obtain ⟨t, htb, h₃, h₄⟩ := hb
  refine ⟨s ++ t, by rw [run_append, hsa, htb], ?_, ?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (h₁ u) (fun h => (h₃ _ h).mono hk hd)
  intro u v huv
  rcases List.append_eq_append_iff.mp huv with ⟨w, hw, ht⟩ | ⟨w, hw, _⟩
  · obtain ⟨hm', hn⟩ := h₄ w v ht
    rw [hw, run_append, hsa]
    refine ⟨hm'.comp hm, ?_⟩
    intro z hz
    rw [Function.comp_apply, ← dist_eq_norm]
    apply (dist_triangle _ (A z) z).trans
    rw [dist_eq_norm, dist_eq_norm]
    exact (add_le_add (hn _ (hm hz)) (he _ hz)).trans hs
  · exact h₂ u w hw

end AnalyticOverlaps.Field
