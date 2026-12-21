import JointImages.Digits.Subtables
import JointImages.Digits.Diagonal

/-!
# The countable menu at the start of §6

The first index enumerates bases, the second enumerates target maps.
The table at size n works for the full initial square, including every
active subset. Early stages may be discarded.
-/

open Filter
noncomputable section
namespace JointImages.Digits

variable {I : ℕ → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
  {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, FiniteDimensional ℝ (E j)] [∀ j, MeasurableSpace (E j)]
  [∀ j, OpensMeasurableSpace (E j)]

/-- The same alphabet can be reused for all the blocks of a stage. The
cardinality and the allowed ball constant use the same vanishing error. -/
theorem countable_menu (v : ∀ b j, I b → E j) (C : ℕ → ℝ) :
    ∃ m : ℕ → ℕ, ∃ ε : ℕ → ℝ,
      Monotone m ∧ Tendsto m atTop atTop ∧ Antitone ε ∧ Tendsto ε atTop (nhds 0) ∧
      (∀ n, 0 < ε n ∧ ε n < 1) ∧
      ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℝ, ∃ ha : A.Nonempty,
        Admissible A n (ε n) ∧ ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ (2 : ℝ) ^ (ε n * n) ∧
          ∀ b < m n, ∀ j < m n, ∀ S : Finset (I b),
            Controls ha n K (C j) (fun i : ↥S => v b j i) := by
  let P := fun k n : ℕ => ∃ A : Finset ℝ, ∃ ha : A.Nonempty,
    Admissible A n (precision k) ∧ ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ (2 : ℝ) ^ (precision k * n) ∧
      ∀ b < k, ∀ j < k, ∀ S : Finset (I b), Controls ha n K (C j) (fun i : ↥S => v b j i)
  have hp (k : ℕ) : ∀ᶠ n in atTop, P k n := by
    obtain ⟨K, hK, h⟩ := all_subtables (F := Fin k × Fin k)
      (I := fun f => I f.1) (E := fun f => E f.2)
      (fun f => v f.1 f.2) (fun f => C f.2)
    have hk := precision_bounds k
    filter_upwards [h (precision k) hk.1 hk.2, absorb_constant K hk.1] with n hn hc
    obtain ⟨A, ha, hA, hmaps⟩ := hn
    refine ⟨A, ha, hA, K, hK, hc, ?_⟩
    intro b hb j hj S
    exact hmaps (⟨b, hb⟩, ⟨j, hj⟩) S
  obtain ⟨m, hm, ht, hgood⟩ := slow_diagonal hp
  exact ⟨m, precision ∘ m, hm, ht, precision_antitone.comp_monotone hm,
    precision_limit.comp ht, fun n => precision_bounds (m n), hgood⟩

end JointImages.Digits
