import ChainOptima.FamilyGap
import Mathlib.Data.Finset.MulAntidiagonal

/-! The negatives of bounded-length sums of a sparse nonnegative
weight are partially well ordered. Finitely many such weights have
finitely many Pareto-optimal attainable vectors, with no closure
assumption on the family of configurations. -/

noncomputable section
namespace ChainOptima

open scoped Classical Pointwise

variable {α ι : Type*} {w : α → ℝ} {n : ℕ}

theorem FiniteUpper.neg_range (hw : FiniteUpper w) (h0 : ∀ x, 0 ≤ w x) :
    (Set.range (fun x => -w x)).IsPWO := by
  apply Set.partiallyWellOrderedOn_iff_exists_lt.mpr
  intro f hf
  by_cases h : ∃ m k, m < k ∧ f m ≤ f k
  · exact h
  have hd (m k : ℕ) (hm : m < k) : f k < f m :=
    lt_of_not_ge fun hh => h ⟨m,k,hm,hh⟩
  have hn : f 1 < 0 := by
    obtain ⟨x,hx⟩ := hf 0
    exact (hd 0 1 Nat.zero_lt_one).trans_le (hx ▸ neg_nonpos.mpr (h0 x))
  have he := (hw _ (neg_pos.mpr hn)).image (fun x => -w x)
  have hh (k : ℕ) : f (k+2) ∈ (fun x => -w x) '' {x | -f 1 ≤ w x} := by
    obtain ⟨x,hx⟩ := hf (k+2)
    have hl := hd 1 (k+2) (by omega)
    refine ⟨x,?_,hx⟩
    change -f 1 ≤ w x
    dsimp at hx
    linarith only [hx,hl]
  obtain ⟨i,j,hij,hle⟩ := Set.PartiallyWellOrderedOn.exists_lt he.isPWO hh
  exact ⟨i+2,j+2,Nat.add_lt_add_right hij 2,hle⟩

def negSums (w : α → ℝ) (n : ℕ) : Set ℝ :=
  {z | ∃ T : Finset α, T.card ≤ n ∧ z = -(∑ x ∈ T, w x)}

theorem FiniteUpper.neg_sums (hw : FiniteUpper w) (h0 : ∀ x, 0 ≤ w x) (n : ℕ) :
    (negSums w n).IsPWO := by
  induction n with
  | zero =>
    apply (Set.isPWO_singleton (0:ℝ)).mono
    rintro _ ⟨T,hT,rfl⟩
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)]
    simp
  | succ n ih =>
    refine (((hw.neg_range h0).add ih).insert 0).mono ?_
    rintro _ ⟨T,hT,rfl⟩
    rcases T.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    refine Or.inr (Set.mem_add.mpr ⟨-w x,⟨x,rfl⟩,-(∑ y ∈ T.erase x, w y),
      ⟨T.erase x,?_,rfl⟩,?_⟩)
    · rw [Finset.card_erase_of_mem hx]
      omega
    rw [← neg_add,Finset.add_sum_erase _ _ hx]

variable [Finite ι] {W : ι → α → ℝ} {P : Set (Finset α)}

def costs (W : ι → α → ℝ) (T : Finset α) : ι → ℝ :=
  fun i => -(∑ x ∈ T, W i x)

theorem costs_pwo (hW : ∀ i, FiniteUpper (W i)) (h0 : ∀ i x, 0 ≤ W i x)
    (hn : ∀ T ∈ P, T.card ≤ n) : ((costs W) '' P).IsPWO := by
  have h := Set.IsPWO.pi (fun i => (hW i).neg_sums (h0 i) n)
  refine h.mono ?_
  rintro _ ⟨T,hT,rfl⟩
  exact fun _ _ => ⟨T,hn T hT,rfl⟩

def frontier (W : ι → α → ℝ) (P : Set (Finset α)) :=
  {v | Minimal (· ∈ (costs W) '' P) v}

theorem frontier_finite (hW : ∀ i, FiniteUpper (W i)) (h0 : ∀ i x, 0 ≤ W i x)
    (hn : ∀ T ∈ P, T.card ≤ n) : (frontier W P).Finite := by
  apply (setOf_minimal_antichain (· ∈ (costs W) '' P)).finite_of_partiallyWellOrderedOn
  exact (costs_pwo hW h0 hn).mono (fun _ hv => hv.1)

end ChainOptima
