import CoordinateLaws.CapWindow
import CoordinateLaws.OrderCount

/-! Count actual leading vectors without a general-position assumption.
At a multiple tie exactly one new leading vector is counted. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical
variable {ι : Type*} [Fintype ι] {c d e : ι → ℕ} {q t u : ℝ}

def activeLines (c : ι → ℕ) : Finset (ι → ℕ) :=
  (pool c).filter fun d => ∃ q : ℝ, 0 < q ∧ ∀ e, Maximizes q c e ↔ e = d

variable [Nonempty ι]

theorem equal_slope_max (hq : 0 ≤ q) (hd : Maximizes q c d) (he : Maximizes q c e)
    (hm : meanLog d = meanLog e) : d = e := by
  rcases le_or_gt q 1 with h | h
  · obtain ⟨i, hi, rfl⟩ := optimal_cap hq h hd
    obtain ⟨j, hj, rfl⟩ := optimal_cap hq h he
    have heq := le_antisymm (raw_max hq he (mem_of_max hq hd))
      (raw_max hq hd (mem_of_max hq he))
    rw [logValue, logValue, hm] at heq
    have hij := (capLog_strict c).injOn hi hj (add_right_cancel heq)
    rw [hij]
  rw [optimal_prefix h hd, optimal_prefix h he, hm]

theorem max_between (hu : 0 ≤ u) (huq : u ≤ q) (hqt : q ≤ t)
    (hl : Maximizes u c d) (hr : Maximizes t c d) : Maximizes q c d := by
  apply max_of_pool (hu.trans huq) (mem_of_max hu hl)
  intro e he
  rcases le_total (meanLog d) (meanLog e) with h | h
  · have hm := raw_max ((hu.trans huq).trans hqt) hr he
    rw [raw_affine, raw_affine] at hm ⊢
    linarith only [hm, mul_nonneg (sub_nonneg.mpr hqt) (sub_nonneg.mpr h)]
  have hm := raw_max hu hl he
  rw [raw_affine, raw_affine] at hm ⊢
  linarith only [hm, mul_nonneg (sub_nonneg.mpr huq) (sub_nonneg.mpr h)]

theorem unique_off_vertices (hq : 0 ≤ q) (hn : q ∉ vertices c)
    (hd : Maximizes q c d) (e : ι → ℕ) : Maximizes q c e ↔ e = d := by
  refine ⟨fun he => ?_, fun h => h.symm ▸ hd⟩
  apply equal_slope_max hq he hd
  rcases lt_trichotomy (meanLog e) (meanLog d) with h | h | h
  · exact False.elim (hn (mem_vertices.mpr ⟨hq, Or.inr ⟨_, _, he, hd, h⟩⟩))
  · exact h
  exact False.elim (hn (mem_vertices.mpr ⟨hq, Or.inr ⟨_, _, hd, he, h⟩⟩))

theorem after_vertex (hc : ∀ i, 0 < c i) (u : ℝ) :
    ∃ d, u ∈ vertices c → d ∈ activeLines c ∧
      ∃ q : ℝ, u < q ∧ Maximizes q c d ∧ ∀ t ∈ vertices c, u < t → q < t := by
  by_cases hu : u ∈ vertices c
  · let S := insert (u + 1) ((vertices c).filter (u < ·))
    obtain ⟨v, hv, hmin⟩ := S.exists_min_image id ⟨u + 1, mem_insert_self _ _⟩
    have huv : u < v := by
      rcases mem_insert.mp hv with h | h
      · rw [h]
        exact lt_add_one u
      exact (mem_filter.mp h).2
    obtain ⟨q, huq, hqv⟩ := exists_between huv
    have hq := (mem_vertices.mp hu).1.trans_lt huq
    have hbefore (t : ℝ) (ht : t ∈ vertices c) (hut : u < t) : q < t :=
      hqv.trans_le (hmin t (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ht,hut⟩))))
    have hn : q ∉ vertices c := fun h => (hbefore q h huq).false
    obtain ⟨_, _, hd⟩ := finite_maximum hq.le hc
    exact ⟨_, fun _ => ⟨mem_filter.mpr ⟨mem_of_max hq.le hd, q, hq,
      unique_off_vertices hq.le hn hd⟩, q, huq, hd, hbefore⟩⟩
  exact ⟨c, fun h => False.elim (hu h)⟩

theorem vertices_le_active (hc : ∀ i, 0 < c i) :
    (vertices c).card ≤ (activeLines c).card := by
  choose f hf using after_vertex hc
  have hlt (u v : ℝ) (hu : u ∈ vertices c) (hv : v ∈ vertices c) (huv : u < v) :
      meanLog (f u) < meanLog (f v) := by
    obtain ⟨q, huq, hd, hbefore⟩ := (hf u hu).2
    obtain ⟨t, hvt, he, _⟩ := (hf v hv).2
    have hu' := (mem_vertices.mp hu).1
    obtain h | ⟨a,b,ha,hb,hab⟩ := (mem_vertices.mp hv).2
    · exact False.elim ((hu'.trans_lt huv).ne' h)
    exact lt_of_le_of_lt (slope_mono (hu'.trans huq.le) (hbefore v hv huv) hd ha)
      (hab.trans_le (slope_mono (hu'.trans huv.le) hvt hb he))
  apply card_le_card_of_injOn f (fun u hu => (hf u hu).1)
  intro u hu v hv h
  rcases lt_trichotomy u v with h' | h' | h'
  · exact False.elim ((hlt u v hu hv h').ne (congrArg meanLog h))
  · exact h'
  exact False.elim ((hlt v u hv hu h').ne (congrArg meanLog h.symm))

theorem active_contact (c d : ι → ℕ) :
    ∃ u, d ∈ activeLines c → u ∈ vertices c ∧ Maximizes u c d ∧
      ∃ q : ℝ, u ≤ q ∧ ∀ e, Maximizes q c e ↔ e = d := by
  by_cases hd : d ∈ activeLines c
  · obtain ⟨q,hq,h⟩ := (mem_filter.mp hd).2
    obtain ⟨u,huq,hu,hm⟩ := left_vertex hq.le ((h d).mpr rfl)
    exact ⟨u, fun _ => ⟨mem_vertices.mpr hu, hm, q, huq, h⟩⟩
  exact ⟨0, fun h => False.elim (hd h)⟩

theorem active_le_vertices (c : ι → ℕ) : (activeLines c).card ≤ (vertices c).card := by
  choose f hf using active_contact c
  apply card_le_card_of_injOn f (fun d hd => (hf d hd).1)
  intro d hd e he h
  obtain ⟨hu,hd',q,huq,hq⟩ := hf d hd
  obtain ⟨_,he',t,hut,ht⟩ := hf e he
  rw [← h] at he' hut
  have hu' := (mem_vertices.mp hu).1
  rcases le_total q t with hqt | htq
  · exact ((hq e).mp (max_between hu' huq hqt he' ((ht e).mpr rfl))).symm
  exact (ht d).mp (max_between hu' hut htq hd' ((hq d).mpr rfl))

theorem count_active (hc : ∀ i, 0 < c i) :
    (vertices c).card = (activeLines c).card :=
  le_antisymm (vertices_le_active hc) (active_le_vertices c)

end CoordinateLaws.Optimal
