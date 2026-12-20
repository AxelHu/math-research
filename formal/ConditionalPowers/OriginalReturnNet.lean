import ConditionalPowers.BoxProducts

/-! Passing from a bound for every finite separated list to an actual
finite cover. No compactness of the entire image is required. -/

noncomputable section
open Set Real Metric Filter Topology
open scoped Classical NNReal ENNReal
namespace ConditionalPowers.OriginalReturnInformation

variable {Y : Type} [MetricSpace Y]

def PackingBound (s : Set Y) (r B : ℝ) : Prop :=
  ∀ m : ℕ, ∀ z : Fin m → Y, (∀ i, z i ∈ s) →
    (∀ i j, i ≠ j → r < dist (z i) (z j)) → (m : ℝ) ≤ B

theorem finite_net {s : Set Y} {r B : ℝ} (bound : PackingBound s r B) :
    ∃ n : ℕ, ∃ z : Fin n → Y, (n : ℝ) ≤ B ∧ ∀ x ∈ s, ∃ i, dist x (z i) ≤ r := by
  let P (m : ℕ) := ∃ z : Fin m → Y, (∀ i, z i ∈ s) ∧
    ∀ i j, i ≠ j → r < dist (z i) (z j)
  have zero : P 0 := ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let n := Nat.findGreatest P ⌈B⌉₊
  have maximal : P n := Nat.findGreatest_spec (Nat.zero_le _) zero
  obtain ⟨z,hz,sep⟩ := maximal
  refine ⟨n,z,bound _ z hz sep,?_⟩
  intro x hx
  by_contra! bad
  have mem : ∀ i, (Fin.cons x z : Fin (n+1) → Y) i ∈ s := by
    intro i
    cases i using Fin.cases
    · simpa using hx
    · rename_i a
      simpa using hz a
  have more : ∀ i j, i ≠ j →
      r < dist ((Fin.cons x z : Fin (n+1) → Y) i) ((Fin.cons x z : Fin (n+1) → Y) j) := by
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · rename_i a
      simpa using bad a
    · rename_i a
      simpa [dist_comm] using bad a
    · rename_i a b
      simpa using sep a b (fun h => ne (congrArg Fin.succ h))
  have le : n+1 ≤ ⌈B⌉₊ := by
    exact_mod_cast (bound _ (Fin.cons x z) mem more).trans (Nat.le_ceil _)
  have h : n+1 ≤ n := Nat.le_findGreatest le ⟨_,mem,more⟩
  omega

end ConditionalPowers.OriginalReturnInformation
