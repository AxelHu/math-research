import LineArrangementCutoff.Reduce

/-! Propagation between possible matching edges. -/
open Finset

namespace LineArrangementCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Graph ι → Prop} {a : ι → ℕ} {g : Graph ι} {u v x y : ι}

/-- On three vertices every valid graph is the triangle. -/
theorem Valid.triangle (hg : Valid a g) (hn : Fintype.card ι = 3) (i : ι) :
    g i = univ.erase i := by
  have hsub : g i ⊆ univ.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hj (hg.loopless i), mem_univ _⟩
  apply eq_of_subset_of_card_le hsub
  rw [card_erase_of_mem (mem_univ i), card_univ, hn]
  exact hg.lower i

/-- An oriented pair of different vertices can be the two adjacent lows. -/
def Possible (P : Graph ι → Prop) (u v : ι) : Prop :=
  ∃ g, P g ∧ Pair g u v

theorem Family.lift_pair (fam : Family a P) (hn : 3 ≤ Fintype.card (Rest u v))
    {i j : Rest u v} (h : Possible (Reduced P u v) i j) :
    Possible P i.val j.val := by
  obtain ⟨r, hr, hp⟩ := h
  have hne : i ≠ j := hp.ne (fam.reduced_valid hn hr)
  have hsub : ¬ (univ : Finset (Rest u v)) ⊆ {i, j} := by
    intro hs
    have hle := card_le_card hs
    rw [card_univ, card_pair hne] at hle
    omega
  obtain ⟨w, _, hw⟩ := not_subset.mp hsub
  have hiw : i ≠ w := by rintro rfl; simp at hw
  have hjw : j ≠ w := by rintro rfl; simp at hw
  obtain ⟨z, hz, _, hc, hu, hv⟩ := fam.attach hr w
  refine ⟨z, hz, ⟨?_, ?_, ?_⟩⟩
  · rw [mem_lows, degree_cut (fam.valid hz) hu hv i, hc, if_neg hiw, add_zero]
    exact mem_lows.mp hp.first
  · rw [mem_lows, degree_cut (fam.valid hz) hu hv j, hc, if_neg hjw, add_zero]
    exact mem_lows.mp hp.second
  · rw [← mem_cut, hc]
    exact hp.edge

/-- Two intersecting pairs have a common disjoint pair. -/
theorem third_pair (hn : 5 ≤ Fintype.card ι)
    (h : ¬ ((x ≠ u ∧ x ≠ v) ∧ (y ≠ u ∧ y ≠ v))) :
    ∃ p q : ι, p ≠ q ∧ (p ≠ u ∧ p ≠ v) ∧ (q ≠ u ∧ q ≠ v) ∧
      (x ≠ p ∧ x ≠ q) ∧ (y ≠ p ∧ y ≠ q) := by
  have cover : ∃ z : ι, x ∈ ({u, v, z} : Finset ι) ∧ y ∈ ({u, v, z} : Finset ι) := by
    by_cases hx : x ≠ u ∧ x ≠ v
    · refine ⟨x, by simp, ?_⟩
      have hy : ¬ (y ≠ u ∧ y ≠ v) := fun hh => h ⟨hx, hh⟩
      simp only [mem_insert, mem_singleton]
      tauto
    refine ⟨y, ?_, by simp⟩
    simp only [mem_insert, mem_singleton]
    tauto
  obtain ⟨z, hx, hy⟩ := cover
  let S : Finset ι := {u, v, z}
  have hs : S.card ≤ 3 := by
    calc
      S.card ≤ ({v, z} : Finset ι).card + 1 := card_insert_le _ _
      _ ≤ ({z} : Finset ι).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ = 3 := by rw [card_singleton]
  have ht : 1 < (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    omega
  obtain ⟨p, hp⟩ := card_pos.mp (lt_trans Nat.zero_lt_one ht)
  obtain ⟨q, hq, hqp⟩ := exists_mem_ne ht p
  have np := (mem_sdiff.mp hp).2
  have nq := (mem_sdiff.mp hq).2
  have hu : u ∈ S := by simp [S]
  have hv : v ∈ S := by simp [S]
  exact ⟨p, q, hqp.symm,
    ⟨(ne_of_mem_of_not_mem hu np).symm, (ne_of_mem_of_not_mem hv np).symm⟩,
    ⟨(ne_of_mem_of_not_mem hu nq).symm, (ne_of_mem_of_not_mem hv nq).symm⟩,
    ⟨ne_of_mem_of_not_mem hx np, ne_of_mem_of_not_mem hx nq⟩,
    ⟨ne_of_mem_of_not_mem hy np, ne_of_mem_of_not_mem hy nq⟩⟩

theorem Family.all_pairs (fam : Family a P) (n : ℕ) (hn : Fintype.card ι = 2 * n + 3)
    {x y : ι} (hxy : x ≠ y) : Possible P x y := by
  induction n generalizing ι with
  | zero =>
    obtain ⟨z, hz⟩ := fam.nonempty
    have ht := (fam.valid hz).triangle hn
    refine ⟨z, hz, ⟨?_, ?_, ?_⟩⟩
    · rw [mem_lows, ht, card_erase_of_mem (mem_univ _), card_univ, hn]
    · rw [mem_lows, ht, card_erase_of_mem (mem_univ _), card_univ, hn]
    · rw [ht]
      exact mem_erase.mpr ⟨hxy.symm, mem_univ _⟩
  | succ n ih =>
    have step : ∀ {u v : ι}, Possible P u v → ∀ {i j : ι}, i ≠ j →
        (i ≠ u ∧ i ≠ v) → (j ≠ u ∧ j ≠ v) → Possible P i j := by
      rintro u v ⟨z, hz, p⟩ i j hne hi hj
      have hc := rest_card (p.ne (fam.valid hz))
      have hsize : 3 ≤ Fintype.card (Rest u v) := by omega
      have hnum : Fintype.card (Rest u v) = 2 * n + 3 := by omega
      let i' : Rest u v := ⟨i, hi⟩
      let j' : Rest u v := ⟨j, hj⟩
      have hne' : i' ≠ j' := fun he => hne (congrArg Subtype.val he)
      exact fam.lift_pair hsize (ih (fam.reduce hsize hz p) hnum hne')
    obtain ⟨z, hz, u, hu, v, hv, hv'⟩ := fam.adjacent
    have hp : Possible P u v := ⟨z, hz, hu, hv', hv⟩
    by_cases hd : (x ≠ u ∧ x ≠ v) ∧ (y ≠ u ∧ y ≠ v)
    · exact step hp hxy hd.1 hd.2
    obtain ⟨i, j, hij, hi, hj, hx, hy⟩ := third_pair (by omega) hd
    exact step (step hp hij hi hj) hxy hx hy

theorem Family.labels_zero (fam : Family a P) (n : ℕ) (hn : Fintype.card ι = 2 * n + 3)
    (i : ι) : a i = 0 := by
  have ht : 1 < (univ : Finset ι).card := by rw [card_univ]; omega
  obtain ⟨j, _, hj⟩ := exists_mem_ne ht i
  obtain ⟨z, hz, p⟩ := fam.all_pairs n hn hj.symm
  exact (fam.valid hz).empty p.first

end LineArrangementCutoff
