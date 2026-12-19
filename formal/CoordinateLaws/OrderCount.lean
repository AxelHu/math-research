import CoordinateLaws.WorstOrder

/-! Counting active vertices is cheaper than counting all pairwise
intersections. Assign each switch a maximizing line on its right. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem slope_mono {q t : ℝ} (hq : 0 ≤ q) (hqt : q < t) {c d e : ι → ℕ}
    (hd : Maximizes q c d) (he : Maximizes t c e) : meanLog d ≤ meanLog e := by
  have ht := hq.trans hqt.le
  have h₁ := raw_max hq hd (mem_of_max ht he)
  have h₂ := raw_max ht he (mem_of_max hq hd)
  rw [raw_affine, raw_affine] at h₁ h₂
  by_contra! h
  linarith only [h₁, h₂, mul_pos (sub_pos.mpr hqt) (sub_pos.mpr h)]

theorem vertex_choice {c : ι → ℕ} (hc : ∀ i, 0 < c i) (q : ℝ) :
    ∃ d, q ∈ vertices c → Maximizes q c d ∧
      (0 < q → ∃ e, Maximizes q c e ∧ meanLog e < meanLog d) := by
  by_cases hq : q ∈ vertices c
  · rcases (mem_vertices.mp hq).2 with h | ⟨d,e,hd,he,hs⟩
    · subst q
      obtain ⟨_, _, hd⟩ := finite_maximum (le_refl (0 : ℝ)) hc
      exact ⟨_, fun _ => ⟨hd, fun hpos => False.elim (lt_irrefl _ hpos)⟩⟩
    · exact ⟨e, fun _ => ⟨he, fun _ => ⟨d,hd,hs⟩⟩⟩
  · exact ⟨c, fun h => False.elim (hq h)⟩

theorem vertices_le_pool {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    (vertices c).card ≤ (pool c).card := by
  choose f hf using vertex_choice hc
  have hlt (q t : ℝ) (hq : q ∈ vertices c) (ht : t ∈ vertices c) (hqt : q < t) :
      meanLog (f q) < meanLog (f t) := by
    have hq' := (mem_vertices.mp hq).1
    obtain ⟨e, he, he'⟩ := (hf t ht).2 (hq'.trans_lt hqt)
    exact (slope_mono hq' hqt (hf q hq).1 he).trans_lt he'
  apply card_le_card_of_injOn f
  · exact fun q hq => mem_of_max (mem_vertices.mp hq).1 (hf q hq).1
  intro a ha b hb hab
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((hlt a b ha hb h).ne (congrArg meanLog hab))
  · exact h
  · exact False.elim ((hlt b a hb ha h).ne (congrArg meanLog hab.symm))

theorem prefix_image (c : ι → ℕ) :
    (levels c).image (fullPrefix c) ⊆ univ.image (fun i => fullPrefix c (c i)) := by
  intro d hd
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
  obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup univ_nonempty c
  have hki : k ≤ c i := (mem_Icc.mp hk).2.trans_eq hi
  let S := univ.filter fun j => k ≤ c j
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hki⟩⟩
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image c hs
  have hkj := (mem_filter.mp hj).2
  apply mem_image.mpr
  refine ⟨j, mem_univ j, ?_⟩
  funext l
  by_cases hl : k ≤ c l
  · have hjl := hmin l (mem_filter.mpr ⟨mem_univ l, hl⟩)
    simp [fullPrefix, hl, hjl]
  · have hjl : ¬c j ≤ c l := fun h => hl (hkj.trans h)
    simp [fullPrefix, hl, hjl]

theorem pool_le_rows {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    (pool c).card ≤ ∑ i, c i := by
  obtain ⟨j, _, htop⟩ := univ.exists_mem_eq_sup univ_nonempty c
  have hj : largest c = c j := htop
  have hpos : 1 ≤ largest c := (hc j).trans_le (le_largest c j)
  let A := (levels c).image (cap c)
  let B := (levels c).image (fullPrefix c)
  have ha : A.card ≤ largest c := card_image_le.trans_eq (by simp [levels, Nat.card_Icc])
  have hb : B.card ≤ (univ : Finset ι).card :=
    (card_le_card (prefix_image c)).trans card_image_le
  have hA : c ∈ A := by
    refine mem_image.mpr ⟨largest c, mem_Icc.mpr ⟨hpos, le_rfl⟩, ?_⟩
    exact funext fun i => min_eq_left (le_largest c i)
  have hB : c ∈ B := by
    refine mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hpos⟩, ?_⟩
    exact funext fun i => if_pos (show 1 ≤ c i from hc i)
  have hab : 0 < (A ∩ B).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hA,hB⟩⟩
  have hsum : (univ.erase j).card ≤ ∑ i ∈ univ.erase j, c i := by
    simpa using sum_le_sum (s := univ.erase j) (fun i _ => show 1 ≤ c i from hc i)
  have hcard := card_erase_add_one (mem_univ j)
  have heq := sum_erase_add univ c (mem_univ j)
  have hu := card_union_add_card_inter A B
  change (A ∪ B).card ≤ _
  omega

theorem vertices_le_rows {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    (vertices c).card ≤ ∑ i, c i :=
  (vertices_le_pool hc).trans (pool_le_rows hc)

end CoordinateLaws.Optimal
