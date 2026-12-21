import TrigonometricGaps.Positive

/-!
# Lowering ordered real frequencies

After n positions have been processed, the initial segment comes from the
target list and the remaining positions from the original list. Both the old
and the new mixed lists are strictly increasing. Thus at a strict move the
incoming frequency is absent from the old list, even when the two complete
lists have common elements.
-/

noncomputable section

open Set MeasureTheory

namespace TrigonometricGaps.Exchange

variable {m : ℕ} {a c : Fin m → ℝ}

private def mixed (a c : Fin m → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  if i.val < n then a i else c i

private theorem mixed_strictMono (ha : StrictMono a) (hc : StrictMono c)
    (hle : ∀ i, a i ≤ c i) (n : ℕ) : StrictMono (mixed a c n) := by
  intro i j hij
  have hv := Fin.lt_def.mp hij
  by_cases hj : j.val < n
  · simpa only [mixed, if_pos (hv.trans hj), if_pos hj] using ha hij
  · by_cases hi : i.val < n
    · simpa only [mixed, if_pos hi, if_neg hj] using (hle i).trans_lt (hc hij)
    · simpa only [mixed, if_neg hi, if_neg hj] using hc hij

private theorem replace_index {f g : Fin m → ℝ} (i : Fin m)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hne : g i ≠ f i) (he : ∀ j, j ≠ i → g j = f j) :
    g i ∉ range f ∧ range g = insert (g i) (range f \ {f i}) := by
  constructor
  · rintro ⟨j, hj⟩
    have hji : j ≠ i := by rintro rfl; exact hne hj.symm
    exact hji (hg ((he j hji).trans hj))
  · ext x
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hji : j = i
      · exact mem_insert_iff.mpr (.inl (congrArg g hji))
      · rw [he j hji]
        exact mem_insert_iff.mpr (.inr ⟨⟨j, rfl⟩, fun h => hji (hf h)⟩)
    · intro hx
      rcases mem_insert_iff.mp hx with rfl | ⟨⟨j, rfl⟩, hj⟩
      · exact ⟨i, rfl⟩
      · exact ⟨j, he j (fun h => hj (congrArg f h))⟩

/-- Lower the ordered frequencies one at a time. The strict flag records
whether the list has changed at least once. Equal positions cost no move. -/
theorem Realizes.lower {μ : Measure ℝ} {b L ε : ℝ}
    (h : Realizes μ b L ε (Set.range c) False) (hb : 0 < b)
    (ha : StrictMono a) (hc : StrictMono c) (hp : ∀ i, 0 < a i)
    (hl : ∀ i, c i < L) (hle : ∀ i, a i ≤ c i) (hlt : ∃ i, a i < c i) :
    Realizes μ b L ε (Set.range a) True := by
  have hseq : ∀ n : ℕ, n ≤ m →
      Realizes μ b L ε (range (mixed a c n)) (mixed a c n ≠ c) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hzero : mixed a c 0 = c := by funext i; simp [mixed]
      simpa only [hzero, ne_eq, not_true_eq_false] using h
    | succ n ih =>
      intro hn
      let i : Fin m := ⟨n, hn⟩
      have hprev := ih (Nat.le_of_succ_le hn)
      have hbefore : mixed a c n i = c i := if_neg (lt_irrefl n)
      have hafter : mixed a c (n + 1) i = a i := if_pos (Nat.lt_succ_self n)
      have hother (j : Fin m) (hji : j ≠ i) : mixed a c (n + 1) j = mixed a c n j := by
        have hval : j.val ≠ n := fun he => hji (Fin.ext he)
        simp only [mixed, show j.val < n + 1 ↔ j.val < n by omega]
      rcases (hle i).eq_or_lt with he | hs
      · have heq : mixed a c (n + 1) = mixed a c n := by
          funext j
          by_cases hj : j = i
          · rw [hj, hafter, hbefore, he]
          · exact hother j hj
        rw [heq]
        exact hprev
      · have hchange : mixed a c (n + 1) ≠ c := by
          intro he
          exact hs.ne (hafter.symm.trans (congrFun he i))
        have hne : mixed a c (n + 1) i ≠ mixed a c n i := by
          rw [hafter, hbefore]
          exact hs.ne
        obtain ⟨hnew, hrange⟩ := replace_index i (mixed_strictMono ha hc hle n).injective
          (mixed_strictMono ha hc hle (n + 1)).injective hne hother
        rw [hafter] at hnew
        rw [hrange, hafter, hbefore, eq_true hchange]
        exact hprev.step hb (hp i) hs (hl i) hnew
  have hall : mixed a c m = a := by funext i; exact if_pos i.isLt
  obtain ⟨i, hi⟩ := hlt
  have hne : a ≠ c := fun he => hi.ne (congrFun he i)
  have hfinal := hseq m le_rfl
  rwa [hall, eq_true hne] at hfinal

/-- Average each entry with the reflection of the opposite entry. -/
def reflected (L : ℝ) (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  (a i + L - a i.rev) / 2

theorem reflected_spec {L : ℝ} (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hle : ∀ i, a i + a i.rev ≤ L) :
    StrictMono (reflected L a) ∧ (∀ i, a i ≤ reflected L a i) ∧
      (∀ i, reflected L a i < L) ∧ (∀ i, reflected L a i + reflected L a i.rev = L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    unfold reflected
    linarith [ha hij, ha (Fin.rev_lt_rev.mpr hij)]
  · intro i
    unfold reflected
    linarith [hle i]
  · intro i
    unfold reflected
    linarith [hle i, hp i.rev]
  · intro i
    rw [reflected, reflected, Fin.rev_rev]
    ring

end TrigonometricGaps.Exchange
