import BooleanThreshold.Dynamics

/-! Two-coordinate dynamics and the union bound on arbitrary blocks. -/

noncomputable section
namespace BooleanThreshold

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ : Weights ι} {p : ℝ} {A B : Finset ι} {i j : ι}

omit [Fintype ι] in
private theorem pair_trace (i j : ι) (X : Finset ι) :
    ({i, j} : Finset ι) ∩ X = ({i} ∩ X) ∪ ({j} ∩ X) := by
  rw [← union_inter_distrib_right]
  simp

omit [Fintype ι] in
theorem active_pair (hne : i ≠ j) (X : Finset ι) :
    active {i,j} X = 2 * hit {i,j} X - hit {i} X - hit {j} X := by
  have h₁ : ({i} : Finset ι) ≠ {i,j} := by
    intro h
    have : j ∈ ({i} : Finset ι) := by rw [h]; simp
    exact hne (mem_singleton.mp this).symm
  have h₂ : ({j} : Finset ι) ≠ {i,j} := by
    intro h
    have : i ∈ ({j} : Finset ι) := by rw [h]; simp
    exact hne (mem_singleton.mp this)
  unfold active hit
  rw [pair_trace]
  by_cases hi : i ∈ X
  · rw [singleton_inter_of_mem hi]
    by_cases hj : j ∈ X
    · rw [singleton_inter_of_mem hj]
      norm_num
    · rw [singleton_inter_of_notMem hj, union_empty, if_neg (singleton_ne_empty _), if_neg h₁]
      norm_num
  · rw [singleton_inter_of_notMem hi, empty_union]
    by_cases hj : j ∈ X
    · rw [singleton_inter_of_mem hj, if_neg (singleton_ne_empty _), if_neg h₂]
      norm_num
    · rw [singleton_inter_of_notMem hj]
      norm_num

theorem Marginals.pair_mass (hμ : Marginals μ p) (hne : i ≠ j) :
    partialMass μ {i,j} = 2 * excess μ p {i,j} := by
  have e : partialMass μ {i,j} =
      2 * expect μ (hit {i,j}) - expect μ (hit {i}) - expect μ (hit {j}) := by
    unfold partialMass expect
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [active_pair hne]
    ring
  rw [e, hμ.singleton, hμ.singleton, excess]
  ring

theorem Marginals.pair_loss (hμ : Marginals μ p) (hne : i ≠ j) :
    loss μ μ {i,j} = 2 * excess μ p {i,j} ^ 2 := by
  have e : loss μ μ {i,j} = partialMass μ {i,j} * excess μ p {i,j} := by
    rw [loss_row μ μ p, partialMass, expect, Finset.sum_mul]
    refine Finset.sum_congr rfl fun X _ => ?_
    unfold active
    rw [pair_trace]
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
      simp [hi, hj, singleton_inter_of_mem, singleton_inter_of_notMem, hμ.zero_singleton]
  rw [e, hμ.pair_mass hne]
  ring

theorem Marginals.pair_recurrence (hμ : Marginals μ p) (hne : i ≠ j) (n : ℕ) :
    excess (orbit μ (n+1)) p {i,j} =
      excess (orbit μ n) p {i,j} - excess (orbit μ n) p {i,j} ^ 2 := by
  rw [hμ.step, advance, (hμ.iterate n).pair_loss hne]
  ring

theorem Marginals.pair_bound (hμ : Marginals μ p) (hne : i ≠ j) (n : ℕ) :
    excess (orbit μ n) p {i,j} ≤ 1 / ((n : ℝ)+2) := by
  induction n with
  | zero =>
    have e := hμ.toProbability.partial_le_one {i,j}
    rw [hμ.pair_mass hne] at e
    rw [orbit]
    norm_num
    linarith
  | succ n ih =>
    rw [hμ.pair_recurrence hne, Nat.cast_succ]
    have hu : 1 / ((n:ℝ)+2) ≤ (1:ℝ)/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs := mul_nonneg (sub_nonneg.mpr ih)
      (show 0 ≤ 1-1/((n:ℝ)+2)-excess (orbit μ n) p {i,j} by linarith)
    have ht : 1 / ((n:ℝ)+2) - (1 / ((n:ℝ)+2))^2 ≤ 1 / ((n:ℝ)+1+2) := by
      field_simp
      nlinarith
    nlinarith only [hs, ht]

omit [Fintype ι] in
theorem hit_submodular (A B X : Finset ι) :
    hit (A ∪ B) X + hit (A ∩ B) X ≤ hit A X + hit B X := by
  have ha := hit_mono (show A ∩ B ⊆ A from inter_subset_left) X
  have hb := hit_mono (show A ∩ B ⊆ B from inter_subset_right) X
  have htop : hit (A ∪ B) X ≤ 1 := by
    unfold hit
    split <;> norm_num
  by_cases hA : A ∩ X = ∅
  · have he : hit (A ∪ B) X = hit B X := by
      simp only [hit, union_inter_distrib_right, hA, empty_union]
    linarith
  have hA' : hit A X = 1 := if_neg hA
  linarith

theorem Marginals.subadditive (hμ : Marginals μ p) (hab : (A ∩ B).Nonempty) :
    excess μ p (A ∪ B) ≤ excess μ p A + excess μ p B := by
  have h : excess μ p (A ∪ B) + excess μ p (A ∩ B) ≤ excess μ p A + excess μ p B := by
    have h' : expect μ (hit (A ∪ B)) + expect μ (hit (A ∩ B)) ≤
        expect μ (hit A) + expect μ (hit B) := by
      unfold expect
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun X _ => ?_
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hit_submodular A B X) (hμ.nonneg X)
    unfold excess
    linarith only [h']
  linarith only [h, hμ.nonnegative hab]

theorem Marginals.crude (hμ : Marginals μ p) (n : ℕ) (ha : A.Nonempty) :
    excess (orbit μ n) p A ≤ ((A.card : ℝ)-1) / ((n:ℝ)+2) := by
  induction A using Finset.induction_on with
  | empty => exact (not_nonempty_empty ha).elim
  | @insert i A hi ih =>
    have hcard := Finset.card_insert_of_notMem hi
    by_cases he : A = ∅
    · subst A
      simp [(hμ.iterate n).zero_singleton]
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr he
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    have hab : (A ∩ {i,j}).Nonempty := ⟨j, mem_inter.mpr ⟨hj, by simp⟩⟩
    have hu := (hμ.iterate n).subadditive hab
    have heq : A ∪ {i,j} = insert i A := by
      ext a
      simp only [mem_union, mem_insert, mem_singleton]
      by_cases h : a = j
      · subst a
        simp [hj]
      · simp [h, or_comm]
    rw [heq] at hu
    rw [hcard, Nat.cast_succ]
    refine hu.trans ((add_le_add (ih ⟨j,hj⟩) (hμ.pair_bound hne n)).trans ?_)
    rw [← add_div]
    exact le_of_eq (by ring)

end BooleanThreshold
