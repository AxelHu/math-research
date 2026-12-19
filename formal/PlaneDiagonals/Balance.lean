import PlaneDiagonals.Clique

/-! Double counting, clique growth and the obstruction at saturation. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {D : ℕ} {a : ι → ℕ} {P : Graph ι → Prop} {g : Graph ι} {H : Finset ι}

def Total (a : ι → ℕ) (P : Graph ι → Prop) (S : ℤ) : Prop :=
  ∀ {g}, P g → ∑ i, degree a g i = S

def balance (D e : ℕ) (S : ℤ) (h : ℕ) : ℤ :=
  (D : ℤ) * (e - (h : ℤ)) - S + (h : ℤ) * (h - (1 : ℤ))

omit [Fintype ι] in
theorem crossings (g : Graph ι) (s : ∀ i j, i ∈ g j → j ∈ g i) (H U : Finset ι) :
    (∑ i ∈ U, ((g i ∩ H).card : ℤ)) = ∑ j ∈ H, ((g j ∩ U).card : ℤ) := by
  have count (i : ι) (A : Finset ι) :
      ((g i ∩ A).card : ℤ) = ∑ j ∈ A, if j ∈ g i then 1 else 0 := by
    rw [sum_boole]
    congr 2
    ext j
    simp [and_comm]
  simp_rw [count]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp only [show j ∈ g i ↔ i ∈ g j from ⟨s j i, s i j⟩]

variable {S : ℤ}

theorem balance_eq (R : Rules D a P) (T : Total a P S) (C : Clique a P H)
    (hg : P g) (hf : Full H g) :
    (∑ i ∈ univ \ H, (D - degree a g i - (g i ∩ H).card)) =
      balance D (Fintype.card ι) S H.card := by
  have inner : (∑ j ∈ H, degree a g j) =
      ∑ j ∈ H, ((H.card - (1 : ℤ)) + (g j ∩ (univ \ H)).card) := by
    apply sum_congr rfl
    intro j hj
    have hi : g j ∩ H = H.erase j := by
      ext t
      rw [mem_inter, mem_erase]
      exact ⟨fun h => ⟨ne_of_mem_of_not_mem h.1 (R.loopless hg j), h.2⟩,
        fun h => ⟨hf j hj t h.2 h.1.symm, h.2⟩⟩
    have hu : g j ∩ (univ \ H) = g j \ H := by ext; simp
    have hc := card_inter_add_card_sdiff (g j) H
    rw [hi, card_erase_of_mem hj] at hc
    rw [degree, C.1 j hj, hu]
    have hp := card_pos.mpr ⟨j, hj⟩
    omega
  have hsum := sum_sdiff (f := degree a g) (subset_univ H)
  rw [T hg, inner, sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    crossings g (R.symm hg) H (univ \ H), card_sdiff_of_subset (subset_univ H), card_univ,
    Nat.cast_sub (by simpa using card_le_card (subset_univ H))]
  unfold balance
  linarith

theorem Rules.grow (R : Rules D a P) (T : Total a P S) (C : Clique a P H)
    (hpos : 0 < balance D (Fintype.card ι) S H.card) :
    2 * H.card + 2 ≤ D ∧ ∃ v ∉ H, Clique a P (insert v H) := by
  obtain ⟨g, Z⟩ := C.choose
  rw [← balance_eq R T C Z.mem Z.full] at hpos
  have low : ∃ i ∈ univ \ H, degree a g i + (g i ∩ H).card < (D : ℤ) := by
    by_contra! h
    exact (not_le.mpr hpos) (sum_nonpos fun i hi => by have := h i hi; omega)
  obtain ⟨i, hi, hd⟩ := low
  have hn := (mem_sdiff.mp hi).2
  obtain ⟨ha, he⟩ := Z.forced R hn hd
  refine ⟨?_, i, hn, C.extend Z.mem Z.full (R.symm Z.mem) ha he⟩
  have hl := R.lower Z.mem i
  rw [degree, ha, inter_eq_right.mpr he] at hd
  omega

theorem Rules.clique (R : Rules D a P) (T : Total a P S) (h : ℕ)
    (hpos : ∀ i < h, 0 < balance D (Fintype.card ι) S i) :
    ∃ H, H.card = h ∧ Clique a P H := by
  induction h with
  | zero =>
    obtain ⟨g, hg⟩ := R.nonempty
    exact ⟨∅, card_empty, by simp, g, hg, by simp [Full]⟩
  | succ h ih =>
    obtain ⟨H, he, C⟩ := ih fun i hi => hpos i (by omega)
    obtain ⟨v, hv, C'⟩ := (R.grow T C (hpos _ (by omega))).2
    exact ⟨_, by rw [card_insert_of_notMem hv, he], C'⟩

theorem Rules.obstruction (R : Rules D a P) (T : Total a P S) (h : ℕ)
    (hpos : ∀ i ≤ h, 0 < balance D (Fintype.card ι) S i) :
    2 * h + 2 ≤ D := by
  obtain ⟨H, he, C⟩ := R.clique T h fun i hi => hpos i hi.le
  rw [← he]
  exact (R.grow T C (hpos _ he.le)).1

end PlaneDiagonals
