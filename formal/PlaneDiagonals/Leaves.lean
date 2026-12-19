import PlaneDiagonals.Balance

/-! For degree parameter two, a maximum at a zero-label center
forces every neighbor to be a leaf. A second move excludes outsiders. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g : Graph ι} {c : ι}

def Leaves (g : Graph ι) (c : ι) : Prop := ∀ i ∈ g c, g i = {c}

omit [Fintype ι] [DecidableEq ι] in
theorem singleton_full (c : ι) (g : Graph ι) : Full {c} g := by
  intro i hi j hj h
  exact (h ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim

theorem Best.leaves (Z : Best P {c} g) (R : Rules 2 a P)
    (T : Total a P (2 * (Fintype.card ι : ℤ) - 2)) (h : a c = 0) :
    Leaves g c := by
  have C : Clique a P {c} :=
    ⟨by simpa using h, g, Z.mem, Z.full⟩
  let f : ι → ℤ := fun i => 2 - degree a g i - (g i ∩ {c}).card
  have eq : ∑ i ∈ univ \ {c}, f i = 0 := by
    rw [show (∑ i ∈ univ \ {c}, f i) = _ from balance_eq R T C Z.mem Z.full]
    rw [balance, card_singleton]
    push_cast
    ring
  have nonpos (i : ι) (hi : i ∈ univ \ {c}) : f i ≤ 0 := by
    by_contra! hh
    dsimp [f] at hh
    obtain ⟨ha, hs⟩ := Z.forced R (mem_sdiff.mp hi).2 (by omega)
    rw [degree, ha, inter_eq_right.mpr hs, card_singleton] at hh
    have := R.lower Z.mem i
    omega
  intro i hi
  have hi' : i ∈ univ \ {c} :=
    mem_sdiff.mpr ⟨mem_univ _, fun he => R.loopless Z.mem c (mem_singleton.mp he ▸ hi)⟩
  have zero : f i = 0 := by
    by_contra hne
    have : ∑ i ∈ univ \ {c}, f i < ∑ _i ∈ (univ \ {c} : Finset ι), (0 : ℤ) :=
      sum_lt_sum nonpos ⟨i, hi', (nonpos i hi').lt_of_ne hne⟩
    simp [eq] at this
  have hs : {c} ⊆ g i := singleton_subset_iff.mpr (R.symm Z.mem _ _ hi)
  dsimp [f] at zero
  rw [degree, inter_eq_right.mpr hs, card_singleton] at zero
  have hp := R.positive Z.mem i
  exact (eq_of_subset_of_card_le hs (by rw [card_singleton]; omega)).symm

omit [Fintype ι] in
theorem Leaves.universal (L : Leaves g c) (R : Rules 2 a P) (hg : P g) :
    ∀ j, j ≠ c → j ∈ g c := by
  induction hn : (g c).card using Nat.strong_induction_on generalizing g with
  | h n ih =>
    intro j hj
    by_contra hj'
    have hl := R.lower hg c
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (g c).card by omega)
    have hij := ne_of_mem_of_not_mem hi hj'
    have hd : (g i).card = 1 := by rw [L i hi, card_singleton]
    have ha : a i = 0 := by have := R.positive hg i; omega
    have hmiss : j ∉ g i := by rw [L i hi, mem_singleton]; exact hj
    obtain ⟨y, v, hy, _, ex⟩ := R.move hg ha hij hmiss ∅ (by simp [hd])
    have he := ex.remove
    rw [L i hi, mem_singleton] at he
    subst v
    have ly : Leaves y c := by
      intro k hk
      rw [ex.at_old] at hk
      obtain ⟨hki, hk⟩ := mem_erase.mp hk
      rw [ex.away k hki (ne_of_mem_of_not_mem hk hj')
        (ne_of_mem_of_not_mem hk (R.loopless hg c))]
      exact L k hk
    have dec : (y c).card < n := by rw [ex.at_old, ← hn]; exact card_lt_card (erase_ssubset hi)
    have hnew := ih _ dec ly hy rfl j hj
    rw [ex.at_old] at hnew
    exact hj' (mem_of_mem_erase hnew)

theorem Rules.star_at (R : Rules 2 a P)
    (T : Total a P (2 * (Fintype.card ι : ℤ) - 2)) (hc : a c = 0) :
    ∃ g, P g ∧ Leaves g c ∧ ∀ i, i ≠ c → i ∈ g c := by
  obtain ⟨x, hx⟩ := R.nonempty
  have C : Clique a P {c} := ⟨by simpa using hc, x, hx, singleton_full _ _⟩
  obtain ⟨g, Z⟩ := C.choose
  have L := Z.leaves R T hc
  exact ⟨g, Z.mem, L, L.universal R Z.mem⟩

theorem Rules.stars (R : Rules 2 a P)
    (T : Total a P (2 * (Fintype.card ι : ℤ) - 2)) :
    (∀ i, a i = 0) ∧
    (∀ c, ∃ g, P g ∧ Leaves g c ∧ ∀ i, i ≠ c → i ∈ g c) := by
  obtain ⟨H, hs, C⟩ := R.clique T 1 (by
    intro i hi
    have : i = 0 := by omega
    rw [this, balance]
    push_cast
    omega)
  obtain ⟨c, rfl⟩ := card_eq_one.mp hs
  have ha := C.1 c (mem_singleton_self _)
  obtain ⟨g, hg, L, U⟩ := R.star_at T ha
  have hz (i : ι) : a i = 0 := by
    by_cases h : i = c
    · rwa [h]
    have hp := R.positive hg i
    rw [L i (U i h), card_singleton] at hp
    omega
  exact ⟨hz, fun i => R.star_at T (hz i)⟩

end PlaneDiagonals
