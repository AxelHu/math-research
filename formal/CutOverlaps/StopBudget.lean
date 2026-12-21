import CutOverlaps.CrossedLevels
import CutOverlaps.PositiveTails

/-! One set and one probability threshold for every block length,
every adaptive collection of integer levels, every multiplier
and every sequence of scales with bounded relative drops. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Continuations

variable {A : Type*} [MeasurableSpace A] {p : Process A} {x : Path A} {a b D : ℕ}
    {κ β η ε : ℝ} {E : Set (Path A)} {φ : ℕ → ℝ}

theorem stop_cost
    (supply : ∀ x : Path A, ∀ i : ℕ, shift i x ∉ E → p.good a κ (block 0 i x))
    (slow : Drop φ D) (pos : 0 ≤ β) (b : ℕ) (U : Finset ℕ) (x : Path A) :
    wasted p a κ b φ β U x ≤ D * ∑ i ∈ Finset.range (b+1), bit E (shift i x) := by
  have all (j : ℕ) :
      (if p.good a κ (block 0 (j+1) x) then (0:ℝ) else ((levels φ β j U).card:ℝ)) ≤
        D * bit E (shift ((j+1:ℕ):ℤ) x) := by
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (bit_nonneg _ _)
    · rename_i bad
      have hit : shift ((j+1:ℕ):ℤ) x ∈ E := by
        by_contra h
        exact bad (supply x (j+1) h)
      rw [bit,indicator_of_mem hit,Pi.one_apply,mul_one]
      exact_mod_cast multiplicity slow pos j U
  rw [Finset.sum_range_succ',mul_add,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ => all i)).trans
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (bit_nonneg _ _)))

theorem Sparse.budget (sparse : Sparse E η x)
    (supply : ∀ x : Path A, ∀ i : ℕ, shift i x ∉ E → p.good a κ (block 0 i x))
    (slow : Drop φ D) (pos : 0 ≤ β) (b : ℕ) (U : Finset ℕ) :
    wasted p a κ b φ β U x ≤ D * ((b+1:ℕ):ℝ) * η :=
  (stop_cost supply slow pos b U x).trans ((mul_le_mul_of_nonneg_left (sparse (b+1))
    (Nat.cast_nonneg D)).trans_eq (mul_assoc _ _ _).symm)

variable [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem every_stop (p : Process A) (hp : p.Positive) (a : ℕ) (freq : 0 < η) (prob : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ G : Set (Path A), MeasurableSet G ∧ p.law.real Gᶜ < ε ∧
      ∀ x ∈ G, ∀ D : ℕ, ∀ φ, Drop φ D → ∀ β : ℝ, 0 ≤ β → ∀ b : ℕ, ∀ U : Finset ℕ,
        wasted p a κ b φ β U x ≤ D * ((b+1:ℕ):ℝ) * η := by
  obtain ⟨q,hq,E,G,_,mG,_,small,hG,good⟩ := all_prefixes p hp a freq prob
  exact ⟨q,hq,G,mG,small,fun x hx _ _ slow _ pos b U =>
    (hG x hx).budget good slow pos b U⟩

end CutOverlaps.Continuations
