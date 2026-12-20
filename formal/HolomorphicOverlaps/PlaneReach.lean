import HolomorphicOverlaps.PlaneItinerary

/-!
# Composing tracked motions

The second list is fixed first. Its compact input margin then determines
the accuracy required of the first list. Padding is performed only
after all the pieces have been joined.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

def Reach {ι : Type*} (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (D L J : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : List (ℂ → ℂ), SmallList Ω φ L ε w ∧
    (∀ x ∈ J, Keeps D w x) ∧ ∀ x ∈ J, dist (run w x) (F x) < ε

variable {ι : Type*} {Ω D L J K : Set ℂ} {φ : ι → ℂ → ℂ} {F H : ℂ → ℂ}
  {δ : ℝ} {w : List (ℂ → ℂ)}

lemma run_copies (w : List (ℂ → ℂ)) (N : ℕ) :
    run (copies w N) = (run w)^[N] := by
  induction N with
  | zero => rfl
  | succ n ih => rw [copies, run_concat, ih, Function.iterate_succ']

lemma SmallList.copies (hw : SmallList Ω φ L δ w) (N : ℕ) :
    SmallList Ω φ L δ (AnalyticOverlaps.Field.copies w N) := by
  induction N with
  | zero => exact fun a ha => (List.not_mem_nil ha).elim
  | succ _ ih => exact ih.append hw

lemma Keeps.copies {x : ℂ} {N : ℕ} (hx : x ∈ D)
    (h : ∀ n : ℕ, n < N → Keeps D w ((run w)^[n] x)) :
    Keeps D (AnalyticOverlaps.Field.copies w N) x := by
  induction N with
  | zero => exact Keeps.empty hx
  | succ n ih =>
    apply (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))).append
    rw [run_copies]
    exact h n (Nat.lt_succ_self _)

lemma Reach.congr (h : Reach Ω φ D L J F) (he : EqOn F H J) :
    Reach Ω φ D L J H := by
  intro ε hε
  obtain ⟨w, hw, hk, hu⟩ := h ε hε
  exact ⟨w, hw, hk, fun x hx => (he hx) ▸ hu x hx⟩

lemma Reach.mono (h : Reach Ω φ D L K F) (hs : J ⊆ K) :
    Reach Ω φ D L J F := by
  intro ε hε
  obtain ⟨w, hw, hk, hu⟩ := h ε hε
  exact ⟨w, hw, fun x hx => hk x (hs hx), fun x hx => hu x (hs hx)⟩

lemma Reach.identity (hs : J ⊆ D) : Reach Ω φ D L J id := by
  intro ε hε
  refine ⟨[], fun _ ha => (List.not_mem_nil ha).elim, fun _ hx => Keeps.empty (hs hx), ?_⟩
  intro x _
  change dist x x < ε
  rwa [dist_self]

theorem Reach.comp (hh : Reach Ω φ D L K H) (hf : Reach Ω φ D L J F)
    (ctx : Stage Ω φ D L) (hc : IsCompact K) (hm : MapsTo F J K) :
    Reach Ω φ D L J (H ∘ F) := by
  intro ε hε
  obtain ⟨v, hv, hkv, hev⟩ := hh (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hu⟩ := hv.input_margin ctx.inner ctx.guard hc hkv (half_pos hε)
  obtain ⟨w, hw, hkw, hew⟩ := hf (min r ε) (lt_min hr hε)
  have hg (x : ℂ) (hx : x ∈ J) := hu _ (hm hx) _ ((hew x hx).trans_le (min_le_left _ _))
  refine ⟨w ++ v, (hw.mono (min_le_right _ _)).append (hv.mono (half_le_self hε.le)),
    fun x hx => (hkw x hx).append (hg x hx).1, ?_⟩
  intro x hx
  rw [run_concat, Function.comp_apply, Function.comp_apply]
  exact (dist_triangle _ (run v (F x)) _).trans_lt
    ((add_lt_add (hg x hx).2 (hev _ (hm hx))).trans_eq (add_halves _))

theorem Reach.package (hf : Reach Ω φ D L J F) (ctx : Stage Ω φ D L)
    (i : ι) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ w : List (Packet ι), Packet.valid Ω φ L ε m w ∧
      J ⊆ Packet.domain D w ∧ ∀ x ∈ J, dist (Packet.eval w x) (F x) < ε := by
  obtain ⟨v, hv, hk, hu⟩ := hf ε he
  filter_upwards [Packet.package hv ctx i] with m hm
  obtain ⟨w, hw, heq⟩ := hm
  refine ⟨w, hw, ?_, ?_⟩
  · rw [Packet.domain, heq]
    exact fun x hx => hk x hx
  · rwa [Packet.eval, heq]

end HolomorphicOverlaps
