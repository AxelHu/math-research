import EvenCotangentTop.Freeze

/-! The double-line conclusion up to the explicit eight-line obstruction. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop}
variable {g z : Graph ι} {v w b : ι} {t h : ℕ}

theorem Eight.size (E : Eight g v w b)
    (sym : ∀ i k, i ∈ g k → k ∈ g i) : Fintype.card ι = 8 := by
  have hvw := E.diff.1
  have hbv := E.diff.2.1
  have hbw := E.diff.2.2
  have he : lows g = (g w ∩ lows g) ∪ g b := by
    ext i
    constructor
    · intro hi
      rcases E.leaf i hi with p | p
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨sym _ _ (by simp [p]), hi⟩))
      exact mem_union.mpr (Or.inr (sym _ _ (by simp [p])))
    intro hi
    exact (mem_union.mp hi).elim (fun hm => (mem_inter.mp hm).2) (fun hm => E.isolated hm)
  have hdis : Disjoint (g w ∩ lows g) (g b) := by
    apply disjoint_left.mpr
    intro i hi hm
    have hw := sym _ _ (mem_inter.mp hi).1
    have hb := sym _ _ hm
    rcases E.leaf i (mem_inter.mp hi).2 with p | p
    · simp [p, hbv, hbw] at hb
    simp [p, hvw.symm, hbw.symm] at hw
  have hl : (lows g).card = 5 := by
    rw [he, card_union_of_disjoint hdis, E.sideCount, E.otherCount]
  have hfull : (univ : Finset ι) = insert v (insert w (insert b (lows g))) := by
    apply Subset.antisymm _ (subset_univ _)
    intro i _
    by_cases hi : i ∈ lows g
    · simp [hi]
    rcases E.all i hi with h | h | h <;> simp [h]
  rw [← card_univ, hfull, card_insert_of_notMem (by
    simp [hvw, hbv.symm, E.high.1]), card_insert_of_notMem (by
    simp [hbw.symm, E.high.2.1]), card_insert_of_notMem E.high.2.2, hl]

def topSum (e t : ℕ) : ℤ := (e : ℤ) * (e - (1 : ℤ)) - t * (t : ℤ) + 2

theorem topBalance (h t i : ℕ) :
    balance (2*h+3) (t+h+2) (topSum (t+h+2) t) i =
    (h + 2 - (i : ℤ))^2 - 2 := by
  unfold balance topSum
  push_cast
  ring

/-- The two saturated blocks are disjoint because their common node
is omitted. Each of their lines carries exactly t − 1 chosen nodes. -/
def PairFound (a : ι → ℕ) (P : Graph ι → Prop) (h : ℕ) : Prop :=
  ∃ g i k, P g ∧ k ∈ g i ∧ a i = 0 ∧ a k = 0 ∧
    (g i).card = h + 2 ∧ (g k).card = h + 2

/-- All lines of the frozen clique are universal. No free labels remain. -/
def Exceptional (a : ι → ℕ) (P : Graph ι → Prop) (h : ℕ) : Prop :=
  (∀ i, a i = 0) ∧ ∃ H : Finset ι, H.card = h ∧ ∃ g, P g ∧
    (∀ i ∈ H, ∀ k, k ≠ i → k ∈ g i) ∧
    ∃ v w b, Eight (induced H g) v w b

theorem joint (hn : Fintype.card ι = t + h + 2) (hh : 1 ≤ h) (ht : 4 ≤ t)
    (R : Rules (2*h+3) a P) (T : Total a P (topSum (Fintype.card ι) t)) :
    PairFound a P h ∨ (t = 6 ∧ Exceptional a P h) := by
  have pos : ∀ i < h, 0 < balance (2*h+3) (Fintype.card ι)
      (topSum (Fintype.card ι) t) i := by
    intro i hi
    rw [hn, topBalance]
    have hx : 2 ≤ (h : ℤ) + 2 - i := by omega
    nlinarith
  obtain ⟨A, hA, C⟩ := R.clique T h pos
  obtain ⟨H, eq, z, Z⟩ := chooseOptimal C
  have he := eq.trans hA
  have hd : 2*h+3 = 2*H.card+3 := by rw [he]
  have hb : balance (2*h+3) (Fintype.card ι) (topSum (Fintype.card ι) t) H.card = 2 := by
    rw [he, hn, topBalance]
    ring
  have red := Z.best.reduce R hd le_rfl
  have total : Total (shifted a H z) (fiber P H z) (3 * (Fintype.card (Outside H) : ℤ) - 2) :=
    Z.residualTotal R T hd hb
  have out := card_outside H
  by_cases hp : PairFound a P h
  · exact Or.inl hp
  have sep : Separate (fiber P H z) := by
    rintro _ ⟨g, F, rfl⟩ i hi k hik hk
    have low (v : Outside H) (hv : v ∈ lows (induced H g)) :
        a v.val = 0 ∧ (g v.val).card = h + 2 := by
      have htwo := mem_lows.mp hv
      have hv0 : shifted a H z v = 0 := by
        have := red.positive (g := induced H g) ⟨g, F, rfl⟩ v
        omega
      obtain ⟨ha, hf⟩ := Z.restore R F hv0
      have hc := card_induced H g v
      rw [inter_eq_right.mpr hf] at hc
      exact ⟨ha, by omega⟩
    exact hp ⟨g, i.val, k.val, F.mem, mem_induced.mp hik, (low i hi).1,
      (low k hk).1, (low i hi).2, (low k hk).2⟩
  have residual : Residual (shifted a H z) (fiber P H z) := ⟨red, total, sep⟩
  rcases residual.classify (by omega) with
    ⟨_, v, w, ⟨g, F, rfl⟩, twin⟩ | ⟨ha, _, v, w, b, ⟨g, F, rfl⟩, shape⟩
  · exact (Z.excludesTwin R hd (by omega) F twin).elim
  have size := shape.size (red.symm ⟨g, F, rfl⟩)
  refine Or.inr ⟨by omega, ?_, H, he, g, F.mem, ?_, v, w, b, shape⟩
  · intro i
    by_cases hi : i ∈ H
    · exact Z.empty _ hi
    exact (Z.restore R F (ha ⟨i, hi⟩)).1
  intro i hi k hk
  by_cases hm : k ∈ H
  · exact (F.best Z.best).full i hi k hm hk.symm
  exact R.symm F.mem _ _ ((Z.restore R F (ha ⟨k, hm⟩)).2 hi)

end EvenCotangentTop
