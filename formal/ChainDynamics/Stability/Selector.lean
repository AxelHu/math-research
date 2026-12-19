import ChainDynamics.Stability.Retract

/-! A measurable nearest point in a finite set for the rank difference.
The choice can be made recursively using only measurable comparisons. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Dimension

open MeasureTheory Finset Filter

variable {X : Type*} [Lattice X] [MeasurableSpace X] (D : Dimension X)

omit [MeasurableSpace X] in
theorem difference_self (x : X) : D.difference x x = 0 := by simp [difference]

omit [MeasurableSpace X] in
theorem difference_eq_zero {x y : X} (h : D.difference x y = 0) : x = y := by
  have hle : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  have he : x ⊓ y = x ⊔ y := by
    apply hle.eq_of_not_lt
    intro hlt
    have hr : D.rankR (x ⊓ y) < D.rankR (x ⊔ y) := Nat.cast_lt.mpr (D.strict hlt)
    exact (sub_pos.mpr hr).ne' h
  apply le_antisymm
  · exact (show x ≤ x ⊔ y from le_sup_left).trans (he.ge.trans inf_le_right)
  · exact (show y ≤ x ⊔ y from le_sup_right).trans (he.ge.trans inf_le_left)

structure Nearest (t : Finset X) (p : X → X) : Prop where
  measurable : Measurable p
  mem : ∀ x, p x ∈ t
  best : ∀ x, ∀ y ∈ t, D.difference x (p x) ≤ D.difference x y

theorem Nearest.fixed {D : Dimension X} {t : Finset X} {p : X → X}
    (hp : D.Nearest t p) {x : X} (hx : x ∈ t) : p x = x := by
  have h := hp.best x x hx
  rw [D.difference_self] at h
  exact (D.difference_eq_zero (le_antisymm h (D.difference_nonneg x (p x)))).symm

variable (op : Operations X)

include op in
theorem difference_comp (hd : Measurable D.dim) {p : X → X} (hp : Measurable p) :
    Measurable (fun x => D.difference x (p x)) :=
  ((D.rankR_measurable hd).comp (op.join.comp (measurable_id.prodMk hp))).sub
    ((D.rankR_measurable hd).comp (op.meet.comp (measurable_id.prodMk hp)))

include op in
theorem nearest_selector (hd : Measurable D.dim) {t : Finset X} (ht : t.Nonempty) :
    ∃ p : X → X, D.Nearest t p := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (not_nonempty_empty ht).elim
  | @insert a t _ ih =>
    by_cases h : t.Nonempty
    · obtain ⟨p, hp⟩ := ih h
      let S := {x : X | D.difference x a ≤ D.difference x (p x)}
      have hs : MeasurableSet S := measurableSet_le (D.difference_measurable op hd a)
        (D.difference_comp op hd hp.measurable)
      let q := S.piecewise (fun _ => a) p
      refine ⟨q, measurable_const.piecewise hs hp.measurable, ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ S
        · simpa only [q, Set.piecewise, if_pos hx] using mem_insert_self a t
        · simpa only [q, Set.piecewise, if_neg hx] using (show p x ∈ insert a t from mem_insert_of_mem (hp.mem x))
      · intro x y hy
        by_cases hx : x ∈ S
        · have hle : D.difference x a ≤ D.difference x (p x) := hx
          simp only [q, Set.piecewise, if_pos hx]
          rcases mem_insert.mp hy with rfl | hy
          · exact le_rfl
          · exact hle.trans (hp.best x y hy)
        · have hle : D.difference x (p x) ≤ D.difference x a := le_of_not_ge hx
          simp only [q, Set.piecewise, if_neg hx]
          rcases mem_insert.mp hy with rfl | hy
          · exact hle
          · exact hp.best x y hy
    · rw [not_nonempty_iff_eq_empty.mp h, insert_empty_eq]
      refine ⟨fun _ => a, measurable_const, fun _ => mem_singleton_self _, ?_⟩
      intro x y hy
      rw [mem_singleton.mp hy]

variable [OrderTop X]

omit [MeasurableSpace X] in
theorem difference_le_top (x y : X) : D.difference x y ≤ D.rankR ⊤ :=
  (sub_le_self _ (Nat.cast_nonneg _)).trans (D.rankR_mono le_top)

theorem Nearest.endpoint_bound {D : Dimension X} {t : Finset X} {p : X → X}
    (hp : D.Nearest t p) {a : X} (ha : ∀ x : X, a ≤ x) (hat : a ∈ t) (ht : ⊤ ∈ t)
    (x : X) : D.difference x (p x) ≤ ((D.dim ⊤ / 2 : ℕ) : ℝ) := by
  have h₁ := hp.best x a hat
  have h₂ := hp.best x ⊤ ht
  rw [difference, difference, sup_eq_left.mpr (ha x), inf_eq_right.mpr (ha x)] at h₁
  rw [difference, difference, sup_top_eq, inf_top_eq] at h₂
  by_cases hx : D.dim x ≤ D.dim ⊤ / 2
  · exact h₁.trans ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hx))
  · refine h₂.trans (sub_le_iff_le_add.mpr ?_)
    unfold rankR
    exact_mod_cast (show D.dim ⊤ ≤ D.dim ⊤ / 2 + D.dim x by omega)

end AnalyticSpectrum.Uncross.Dimension
