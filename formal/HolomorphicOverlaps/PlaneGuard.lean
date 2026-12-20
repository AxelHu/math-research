import HolomorphicOverlaps.PlaneWalk

/-!
# Comparison lists that stay in an invariant open set

We record stability for the entire list, including all prefixes. A
compact family of starting points then tolerates a single positive
input error. This lets successive autonomous flows be approximated
in reverse order of the choice of tolerances.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*}

lemma run_concat (u v : List (ℂ → ℂ)) : run (u ++ v) = run v ∘ run u :=
  word_append id u v

def Keeps (D : Set ℂ) (w : List (ℂ → ℂ)) (x : ℂ) : Prop :=
  ∀ u v, w = u ++ v → run u x ∈ D

def SmallList (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (L : Set ℂ) (δ : ℝ)
    (w : List (ℂ → ℂ)) : Prop := ∀ A ∈ w, Letter Ω φ L δ A

variable {Ω D L K : Set ℂ} {φ : ι → ℂ → ℂ} {δ ε : ℝ}
variable {w w' : List (ℂ → ℂ)} {x : ℂ}

lemma Keeps.start (h : Keeps D w x) : x ∈ D := h [] w rfl

lemma Keeps.finish (h : Keeps D w x) : run w x ∈ D := h w [] (List.append_nil _).symm

lemma Keeps.empty (hx : x ∈ D) : Keeps D [] x := by
  intro u v hu
  have he := (List.append_eq_nil_iff.mp hu.symm).1
  subst u
  exact hx

lemma Keeps.append (h : Keeps D w x) (h' : Keeps D w' (run w x)) : Keeps D (w ++ w') x := by
  intro u v he
  rcases List.append_eq_append_iff.mp he with ⟨t, ht, hv⟩ | ⟨t, ht, _⟩
  · rw [ht, run_concat, Function.comp_apply]
    exact h' t v hv
  exact h u t ht

lemma Keeps.head {a : ℂ → ℂ} (hx : x ∈ D) (ha : Keeps D w (a x)) : Keeps D (a :: w) x := by
  intro u v he
  cases u with
  | nil => exact hx
  | cons b u =>
    obtain ⟨rfl, hu⟩ := List.cons.inj he
    exact ha u v hu

lemma Keeps.tail {a : ℂ → ℂ} (h : Keeps D (a :: w) x) : Keeps D w (a x) := by
  intro u v he
  exact h (a :: u) v (by rw [List.cons_append, ← he])

lemma SmallList.append (h : SmallList Ω φ L δ w) (h' : SmallList Ω φ L δ w') :
    SmallList Ω φ L δ (w ++ w') :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)

lemma SmallList.mono (h : SmallList Ω φ L δ w) (hd : δ ≤ ε) : SmallList Ω φ L ε w :=
  fun a ha => (h a ha).mono (Subset.refl _) hd

lemma SmallList.local_run (h : SmallList Ω φ L δ w) (ho : IsOpen D) (hd : D ⊆ L)
    (hx : Keeps D w x) :
    AnalyticAt ℂ (run w) x ∧ ∀ᶠ y in 𝓝 x, Keeps D w y := by
  induction w generalizing x with
  | nil =>
    exact ⟨analyticAt_id, mem_of_superset (ho.mem_nhds hx.start) (fun _ hy => Keeps.empty hy)⟩
  | cons a w ih =>
    have ha := h a List.mem_cons_self
    obtain ⟨_, _, _, _, hA, _⟩ := ha.data
    have hz := hA x (hd hx.start)
    obtain ⟨hw, hu⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) hx.tail
    refine ⟨hw.comp hz, ?_⟩
    filter_upwards [ho.mem_nhds hx.start, hz.continuousAt.eventually hu] with y hy hy'
    exact Keeps.head hy hy'

lemma SmallList.input_margin (h : SmallList Ω φ L δ w) (ho : IsOpen D) (hd : D ⊆ L)
    (hc : IsCompact K) (hk : ∀ x ∈ K, Keeps D w x) (he : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ y, dist y x < r → Keeps D w y ∧ dist (run w y) (run w x) < ε := by
  have hu : IsOpen {x | Keeps D w x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => (h.local_run ho hd hx).2
  obtain ⟨s, hs, hsub⟩ := hc.exists_cthickening_subset_open hu (fun x hx => hk x hx)
  have hf : ContinuousOn (run w) (cthickening s K) :=
    fun _ hx => (h.local_run ho hd (hsub hx)).1.continuousAt.continuousWithinAt
  obtain ⟨t, ht, hv⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.cthickening.uniformContinuousOn_of_continuous hf) ε he
  refine ⟨min s t, lt_min hs ht, ?_⟩
  intro x hx y hy
  have hm := closedBall_subset_cthickening hx s
    (mem_closedBall.mpr (hy.le.trans (min_le_left _ _)))
  exact ⟨hsub hm, hv y hm x (self_subset_cthickening _ hx) (hy.trans_le (min_le_right _ _))⟩

end HolomorphicOverlaps
