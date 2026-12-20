import PlaneDiagonals.Reduction

/-! A residual graph has corrected degree sum 3n − 2. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The hypothesis used after freezing a clique in the proof of Proposition 5. -/
structure Residual (a : ι → ℕ) (P : Graph ι → Prop) : Prop where
  rules : Rules 3 a P
  total : Total a P (3 * (Fintype.card ι : ℤ) - 2)
  sep : Separate P

structure Peak (P : Graph ι → Prop) (g : Graph ι) : Prop where
  mem : P g
  bound : ∀ y, P y → (lows y).card ≤ (lows g).card

def highPart (g : Graph ι) (v : ι) : Finset ι := g v \ lows g

def distinguished (a : ι → ℕ) (g : Graph ι) (v : ι) : Prop :=
  v ∉ lows g ∧ a v = 0 ∧ (highPart g v).card = 1

def excess (a : ι → ℕ) (g : Graph ι) (i : ι) : ℤ :=
  (if i ∈ lows g then 1 else 0) + degree a g i - 3

variable {a : ι → ℕ} {P : Graph ι → Prop} {g y : Graph ι} {i h v : ι}

namespace Residual

theorem peak (R : Residual a P) : ∃ g, Peak P g := by
  obtain ⟨g, hg, bound⟩ := maximize P (fun y => (lows y).card) R.rules.nonempty
  exact ⟨g, hg, bound⟩

theorem empty (R : Residual a P) (hg : P g) (hi : i ∈ lows g) : a i = 0 := by
  have hp := R.rules.positive hg i
  rw [mem_lows] at hi
  omega

theorem high (R : Residual a P) (hg : P g) (hi : i ∉ lows g) :
    3 + 2 * a i ≤ (g i).card := by
  have hp := R.rules.positive hg i
  have hl := R.rules.lower hg i
  rw [mem_lows] at hi
  omega

theorem swap (R : Residual a P) (hg : P g) (hi : i ∈ lows g)
    (hih : i ≠ h) (hn : h ∉ g i) :
    ∃ y v, P y ∧ Exchange g y i h v := by
  obtain ⟨y, v, hy, _, m⟩ :=
    R.rules.move hg (R.empty hg hi) hih hn ∅ (by simp [mem_lows.mp hi])
  exact ⟨y, v, hy, m⟩

theorem budget (R : Residual a P) (hg : P g) :
    ∑ i, excess a g i = (lows g).card - (2 : ℤ) := by
  have hsum : (∑ i, if i ∈ lows g then (1 : ℤ) else 0) = (lows g).card := by
    rw [← sum_filter]
    simp [lows]
  unfold excess
  rw [sum_sub_distrib, sum_add_distrib, hsum, R.total hg, sum_const, card_univ,
    nsmul_eq_mul]
  omega

theorem nonneg (R : Residual a P) (hg : P g) (i : ι) : 0 ≤ excess a g i := by
  unfold excess degree
  split
  next h =>
    have := R.empty hg h
    rw [mem_lows] at h
    omega
  next h =>
    have := R.high hg h
    omega

theorem two_lows (R : Residual a P) (hg : P g) : 2 ≤ (lows g).card := by
  have h := sum_nonneg (s := (univ : Finset ι)) fun i _ => R.nonneg hg i
  rw [R.budget hg] at h
  omega

theorem degree_le (R : Residual a P) (hg : P g) (v : ι) :
    (g v).card ≤ (lows g).card + 1 + 2 * a v := by
  have h := single_le_sum (s := (univ : Finset ι)) (fun i _ => R.nonneg hg i) (mem_univ v)
  rw [R.budget hg] at h
  unfold excess degree at h
  split at h <;> omega

/-- Old low vertices other than the target cannot lose an edge. -/
theorem more (R : Residual a P) (hg : P g) (hi : i ∈ lows g)
    (hn : h ∉ g i) (m : Exchange g y i h v) (hh : h ∉ lows g) :
    lows g ⊆ lows y := fun _ hj => m.preserve R.sep hg hi hn hj (ne_of_mem_of_not_mem hj hh)

theorem sameLows (R : Residual a P) (G : Peak P g) (hy : P y) (hi : i ∈ lows g)
    (hn : h ∉ g i) (m : Exchange g y i h v) (hh : h ∉ lows g) :
    lows y = lows g :=
  (eq_of_subset_of_card_le (R.more G.mem hi hn m hh) (G.bound y hy)).symm

theorem improve (R : Residual a P) (hg : P g) (hn : h ∉ g i)
    (m : Exchange g y i h v) : (g h).card < (y h).card := by
  have hh : i ∉ g h := fun he => hn (R.rules.symm hg i h he)
  rw [m.at_target, card_insert_of_notMem hh]
  omega

end Residual

omit [DecidableEq ι] in
theorem Peak.of_eq (G : Peak P g) (hy : P y) (he : (lows y).card = (lows g).card) :
    Peak P y :=
  ⟨hy, fun z hz => by rw [he]; exact G.bound z hz⟩

end EvenCotangentTop
