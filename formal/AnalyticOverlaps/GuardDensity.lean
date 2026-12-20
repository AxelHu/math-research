import AnalyticOverlaps.GuardPartial

/-! A dense induced subgraph from the overlap of two partial injections.
We count forward arrows, so a loop contributes one edge and parallel
edges stay distinct. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset

variable {V E : Type*} [DecidableEq V]

def interior (a b : E → V) (F : Finset E) (S : Finset V) :=
  F.filter fun e => a e ∈ S ∧ b e ∈ S

lemma mem_interior {a b : E → V} {F : Finset E} {S : Finset V} (e : E) :
    e ∈ interior a b F S ↔ e ∈ F ∧ a e ∈ S ∧ b e ∈ S := mem_filter

lemma interior_mono (a b : E → V) {F F' : Finset E} {S S' : Finset V}
    (h : F ⊆ F') (hs : S ⊆ S') : interior a b F S ⊆ interior a b F' S' := by
  intro e he
  obtain ⟨he,h1,h2⟩ := (mem_interior e).mp he
  exact (mem_interior e).mpr ⟨h he, hs h1, hs h2⟩

variable [Fintype V]

/-- Finite layer-cake identity used via induction on the support.
The factors 2 and 3 encode the density threshold 3/2. -/
lemma edge_coarea (a b : E → V) (F : Finset E)
    (hs : ∀ S, 2 * (interior a b F S).card ≤ 3 * S.card)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (A : Finset V)
    (hz : ∀ v, v ∉ A → w v = 0) :
    2 * (∑ e ∈ F, min (w (a e)) (w (b e))) ≤ 3 * ∑ v, w v := by
  induction A using Finset.strongInductionOn generalizing w
  rename_i S ih
  · rcases S.eq_empty_or_nonempty with h|h
    · subst S
      have he : w = fun _ => 0 := funext fun v => hz v (notMem_empty v)
      simp [he]
    obtain ⟨x, hx, hmin⟩ := exists_min_image S w h
    let u (v : V) := w v - if v ∈ S then w x else 0
    have hu (v : V) : 0 ≤ u v := by
      unfold u
      split
      · exact sub_nonneg.mpr (hmin v ‹_›)
      · simpa using hw v
    have hz' (v : V) (hv : v ∉ S) : u v = 0 := by simp [u, hz v hv, hv]
    have ht (v : V) (hv : v ∉ S.erase x) : u v = 0 := by
      by_cases he : v = x
      · simp [u, he, hx]
      · exact hz' v fun hm => hv (mem_erase.mpr ⟨he,hm⟩)
    have hind := ih (S.erase x) (erase_ssubset hx) u hu ht
    have hvsum : (∑ v, w v) = (∑ v, u v) + S.card * w x := by
      have hv (v : V) : w v = u v + if v ∈ S then w x else 0 := by
        unfold u
        rw [sub_add_cancel]
      calc
        _ = ∑ v, (u v + if v ∈ S then w x else 0) := sum_congr rfl (fun v _ => hv v)
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter]
          simp
    have he (i j : V) :
        min (w i) (w j) = min (u i) (u j) + if i ∈ S ∧ j ∈ S then w x else 0 := by
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp only [hi, hj, and_self, if_true, u]
          rw [← min_add_add_right, sub_add_cancel, sub_add_cancel]
        · rw [hz j hj, hz' j hj, min_eq_right (hw i), min_eq_right (hu i)]
          simp [hj]
      rw [hz i hi, hz' i hi, min_eq_left (hw j), min_eq_left (hu j)]
      simp [hi]
    have hesum : (∑ e ∈ F, min (w (a e)) (w (b e))) =
        (∑ e ∈ F, min (u (a e)) (u (b e))) + (interior a b F S).card * w x := by
      simp_rw [he]
      rw [sum_add_distrib, ← sum_filter]
      simp [interior]
    have hd : (2:ℝ) * (interior a b F S).card ≤ 3 * S.card := by exact_mod_cast hs S
    rw [hesum, hvsum]
    linarith [mul_le_mul_of_nonneg_right hd (hw x)]

theorem dense_of_weights (a b : E → V) (F : Finset E)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hd : 3 * (∑ v, w v) < 2 * ∑ e ∈ F, min (w (a e)) (w (b e))) :
    ∃ S : Finset V, 3 * S.card < 2 * (interior a b F S).card := by
  by_contra! h
  exact hd.not_ge (edge_coarea a b F h w hw univ (fun v hv => (hv (mem_univ v)).elim))

end AnalyticOverlaps.Guard
