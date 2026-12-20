import EvenCotangentTop.Shapes
import Mathlib.Data.Fintype.Prod

/-! Freeze a maximum cut among all empty cliques of the given order.
This global choice is what excludes two universal residual centers. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

structure Optimal (a : ι → ℕ) (P : Graph ι → Prop) (H : Finset ι) (z : Graph ι) : Prop where
  best : Best P H z
  empty : ∀ i ∈ H, a i = 0
  bound : ∀ A : Finset ι, A.card = H.card → (∀ i ∈ A, a i = 0) →
    ∀ y, P y → Full A y → score A y ≤ score H z

variable {a : ι → ℕ} {P : Graph ι → Prop} {H : Finset ι}
variable {g z : Graph ι} {D : ℕ} {S : ℤ}

theorem chooseOptimal (C : Clique a P H) :
    ∃ A, A.card = H.card ∧ ∃ z, Optimal a P A z := by
  classical
  let feasible := fun t : Finset ι × Graph ι =>
    t.1.card = H.card ∧ (∀ i ∈ t.1, a i = 0) ∧ P t.2 ∧ Full t.1 t.2
  let candidates := univ.filter feasible
  obtain ⟨g, hg, ht⟩ := C.2
  have hne : candidates.Nonempty :=
    ⟨(H, g), mem_filter.mpr ⟨mem_univ _, rfl, C.1, hg, ht⟩⟩
  obtain ⟨⟨A, z⟩, hst, opt⟩ :=
    exists_max_image candidates (fun t => score t.1 t.2) hne
  obtain ⟨hA, ha, hz, hf⟩ := (mem_filter.mp hst).2
  have hb : ∀ B : Finset ι, B.card = A.card → (∀ i ∈ B, a i = 0) →
      ∀ y, P y → Full B y → score B y ≤ score A z :=
    fun B he he' y hy fy =>
      opt (B,y) (mem_filter.mpr ⟨mem_univ _, he.trans hA, he', hy, fy⟩)
  exact ⟨A, hA, z, ⟨hz, hf, hb A rfl ha⟩, ha, hb⟩

namespace Optimal

omit [Fintype ι] [DecidableEq ι] in
theorem frozen (Z : Optimal a P H z) (F : Frozen P H z g) : Optimal a P H g := by
  have he : score H g = score H z :=
    sum_congr rfl fun i hi => by rw [F.same i hi]
  exact ⟨F.best Z.best, Z.empty, fun A he' ha y hy hf => by rw [he]; exact Z.bound A he' ha y hy hf⟩

theorem residualTotal (Z : Optimal a P H z) (R : Rules D a P) (T : Total a P S)
    (hd : D = 2 * H.card + 3)
    (hb : balance D (Fintype.card ι) S H.card = 2) :
    Total (shifted a H z) (fiber P H z) (3 * (Fintype.card (Outside H) : ℤ) - 2) := by
  rintro x ⟨y, F, rfl⟩
  have C : Clique a P H := ⟨Z.empty, z, Z.best.mem, Z.best.full⟩
  have he := (balance_eq R T C F.mem (F.best Z.best).full).trans hb
  have hf : ∀ i, i ∈ univ \ H ↔ i ∉ H := by simp
  have ht : ∑ i : Outside H, (3 - degree (shifted a H z) (induced H y) i) = 2 := by
    calc
      _ = ∑ i : Outside H, ((D : ℤ) - degree a y i.val - (y i.val ∩ H).card) := by
        apply sum_congr rfl
        intro i _
        rw [F.degree_shift Z.best R, hd]
        push_cast
        ring
      _ = 2 := by rwa [sum_subtype _ hf] at he
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at ht
  linarith only [ht]

omit [Fintype ι] in
theorem restore (Z : Optimal a P H z) (R : Rules D a P) (F : Frozen P H z g)
    {v : Outside H} (he : shifted a H z v = 0) :
    a v.val = 0 ∧ H ⊆ g v.val := by
  unfold shifted at he
  rw [← F.cross Z.best R] at he
  have hsub := inter_subset_right (s₁ := g v.val) (s₂ := H)
  have heq := eq_of_subset_of_card_le hsub (by omega)
  exact ⟨by omega, fun j hj => (mem_inter.mp (heq.symm.subset hj)).1⟩

/-- Replacing a clique vertex that misses a neighbor by a universal one
strictly increases the score. -/
theorem replaceCenter (Z : Optimal a P H z) (R : Rules D a P)
    {v w : Outside H} (empty : a v.val = 0) (full : ∀ i, i ≠ v.val → i ∈ z v.val)
    (miss : ¬ H ⊆ z w.val) : False := by
  obtain ⟨j, hj, hn⟩ := not_subset.mp miss
  have hnj : w.val ∉ z j := fun he => hn (R.symm Z.best.mem _ _ he)
  have hsmall : insert j (z j) ⊆ univ.erase w.val := by
    intro i hi
    have hmiss : w.val ∉ insert j (z j) := by
      simp [hnj, (ne_of_mem_of_not_mem hj w.property).symm]
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hi hmiss, mem_univ _⟩
  have hlarge : univ.erase v.val ⊆ z v.val :=
    fun i hi => full i (mem_erase.mp hi).1
  have hs := card_le_card hsmall
  have hl := card_le_card hlarge
  rw [card_insert_of_notMem (R.loopless Z.best.mem j), card_erase_of_mem (mem_univ _)] at hs
  rw [card_erase_of_mem (mem_univ _)] at hl
  have hv : v.val ∉ H.erase j := fun he => v.property (mem_of_mem_erase he)
  have hc : (insert v.val (H.erase j)).card = H.card := by
    rw [card_insert_of_notMem hv, card_erase_of_mem hj]
    have := card_pos.mpr ⟨j,hj⟩
    omega
  have ha : ∀ i ∈ insert v.val (H.erase j), a i = 0 := by
    intro i hi
    rcases mem_insert.mp hi with h | h
    · exact h.symm ▸ empty
    exact Z.empty _ (mem_of_mem_erase h)
  have hf : Full (insert v.val (H.erase j)) z := by
    intro i hi k hk hik
    rcases mem_insert.mp hi with hi' | hi'
    · rw [hi'] at hik ⊢
      exact full k hik.symm
    rcases mem_insert.mp hk with hk' | hk'
    · rw [hk'] at hik ⊢
      exact R.symm Z.best.mem _ _ (full i hik)
    exact Z.best.full _ (mem_of_mem_erase hi') _ (mem_of_mem_erase hk') hik
  have bound := Z.bound _ hc ha z Z.best.mem hf
  unfold score at bound
  rw [sum_insert hv, ← add_sum_erase H _ hj] at bound
  omega

theorem excludesTwin (Z : Optimal a P H z) (R : Rules D a P)
    (hd : D = 2 * H.card + 3) (hh : 1 ≤ H.card) (F : Frozen P H z g)
    {v w : Outside H} (T : Twin (shifted a H z) (induced H g) v w) : False := by
  obtain ⟨ha, he⟩ := Z.restore R F T.empty
  have full : ∀ i, i ≠ v.val → i ∈ g v.val := by
    intro i hi
    by_cases hm : i ∈ H
    · exact he hm
    exact mem_induced.mp (T.universal ⟨i, hm⟩ (fun h => hi (congrArg Subtype.val h)))
  apply (Z.frozen F).replaceCenter R (v := v) (w := w) ha full
  intro hs
  have hf : shifted a H z w = a w.val := by
    rw [shifted, ← F.cross Z.best R, inter_eq_right.mpr hs]
    simp
  have hp := T.positive
  have ht := T.tight
  rw [hf] at hp ht
  have hc := card_induced H g w
  rw [inter_eq_right.mpr hs] at hc
  have := R.positive F.mem _ hp
  omega

end Optimal
end EvenCotangentTop
