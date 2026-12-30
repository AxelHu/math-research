module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Recovery of the Lefschetz filtration from its lowering operator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A grading centered at zero with a degree minus two operator.
Only a locally nilpotent endomorphism and finite sums for each vector
are needed. The individual graded spaces can be infinite dimensional. -/
structure Lefschetz (N : End K V) where
  piece : ℤ → Submodule K V
  part : ℤ → End K V
  part_mem : ∀ i x, part i x ∈ piece i
  decompose : ∀ x, ∃ s : Finset ℤ, (∑ i ∈ s, part i x) = x
  lower : ∀ i x, x ∈ piece i → N x ∈ piece (i-2)
  project : ∀ i x, part i (N x) = N (part (i+2) x)
  nilpotent : ∀ x, ∃ k : ℕ, (N^k) x = 0
  faithful : ∀ k : ℕ, ∀ x ∈ piece k, (N^k) x = 0 → x = 0
  onto : ∀ k : ℕ, ∀ y ∈ piece (-(k:ℤ)), ∃ x ∈ piece k, (N^k) x = y

/-- The filtration expressed without a grading. Allowing b larger than
max(0,a-c) leaves the sum unchanged because images are nested. -/
def intrinsic (N : End K V) (c : ℤ) : Submodule K V :=
  ⨆ a : ℕ, ⨆ b : ℕ, ⨆ (_ : (a:ℤ) - b ≤ c),
    LinearMap.ker (N^(a+1)) ⊓ LinearMap.range (N^b)

namespace Lefschetz

variable {N : End K V} (L : Lefschetz N)

def level (c : ℤ) : Submodule K V := ⨆ i, ⨆ (_ : i ≤ c), L.piece i

lemma lower_power {x : V} {i : ℤ} (hx : x ∈ L.piece i) (n : ℕ) :
    (N^n) x ∈ L.piece (i - 2 * n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, show i - 2 * ((n+1 : ℕ) : ℤ) = i - 2*n - 2 by omega]
    exact L.lower _ _ ih

lemma project_power (x : V) (i : ℤ) (n : ℕ) :
    L.part i ((N^n) x) = (N^n) (L.part (i + 2*n) x) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, L.project, ih,
      show i + 2 + 2*n = i + 2*((n+1:ℕ):ℤ) by omega]

lemma vanish {k : ℕ} {x : V} {i : ℤ} (hx : x ∈ L.piece i)
    (hi : (k:ℤ) ≤ i) (hz : (N^k) x = 0) : x = 0 := by
  have he : (i.toNat:ℤ) = i := by omega
  apply L.faithful i.toNat x (by rwa [he])
  rw [← Nat.sub_add_cancel (show k ≤ i.toNat by omega), pow_add,
    mul_apply_eq_comp, hz, map_zero]

theorem intrinsic_le (c : ℤ) : intrinsic N c ≤ L.level c := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  intro v hv
  obtain ⟨hk, x, rfl⟩ := hv
  have hz : (N^(a+1+b)) x = 0 := by
    rw [pow_add, mul_apply_eq_comp]
    exact hk
  obtain ⟨s, hs⟩ := L.decompose ((N^b) x)
  rw [← hs]
  apply Submodule.sum_mem
  intro i _
  by_cases h : i ≤ c
  · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem h (L.part_mem i _))
  have hhigh : L.part (i+2*b) x = 0 := by
    apply L.vanish (k := a+1+b) (L.part_mem _ _) (by omega)
    have hzero := L.project_power x (i+2*b - 2*(a+1+b:ℤ)) (a+1+b)
    rw [hz, map_zero, show i+2*b - 2*(a+1+b:ℤ) + 2*((a+1+b:ℕ):ℤ) =
      i + 2*b by omega] at hzero
    exact hzero.symm
  rw [L.project_power, hhigh, map_zero]
  exact Submodule.zero_mem _

/-- A homogeneous vector killed by the next power can be corrected
by a vector with the same last image and a prescribed preimage depth. -/
lemma correction (r : ℕ) {x : V} {i c : ℤ}
    (hx : x ∈ L.piece i) (hi : i ≤ c) (hz : (N^(r+1)) x = 0) :
    ∃ z ∈ L.piece i, z ∈ intrinsic N c ∧ (N^r) (x-z) = 0 := by
  by_cases h : (r:ℤ) < i
  · have he := L.vanish hx (by omega) hz
    exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, by rw [he, sub_zero, map_zero]⟩
  let b := ((r:ℤ)-i).toNat
  have hb : (b:ℤ) = r-i := by unfold b; omega
  have ht := L.lower_power hx r
  rw [show i - 2*r = -((r+b:ℕ):ℤ) by omega] at ht
  obtain ⟨y, hy, hy'⟩ := L.onto (r+b) _ ht
  rw [pow_add, mul_apply_eq_comp] at hy'
  refine ⟨(N^b) y, ?_, ?_, by rw [map_sub, hy', sub_self]⟩
  · have hp := L.lower_power hy b
    rwa [show ((r+b:ℕ):ℤ) - 2*b = i by omega] at hp
  · refine Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem b
      (Submodule.mem_iSup_of_mem (show (r:ℤ) - b ≤ c by omega) ?_))
    refine ⟨?_, ⟨y, rfl⟩⟩
    change (N^(r+1)) ((N^b) y) = 0
    rw [pow_succ', mul_apply_eq_comp, hy']
    rwa [pow_succ', mul_apply_eq_comp] at hz

theorem level_le (c : ℤ) : L.level c ≤ intrinsic N c := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  intro x hx
  obtain ⟨k, hk⟩ := L.nilpotent x
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hk
    rw [hk]
    exact Submodule.zero_mem _
  | succ k ih =>
    obtain ⟨z, hz, hzi, he⟩ := L.correction k hx hi hk
    have hm := ih (Submodule.sub_mem _ hx hz) he
    simpa only [sub_add_cancel] using Submodule.add_mem _ hm hzi

theorem intrinsic_eq (c : ℤ) : intrinsic N c = L.level c :=
  le_antisymm (L.intrinsic_le c) (L.level_le c)

/-- Common kernels can be arbitrary subspaces in this comparison. -/
theorem compare (M : Lefschetz N) (W : Submodule K V) (c : ℤ) :
    L.level c ⊓ W = M.level c ⊓ W := by
  rw [← L.intrinsic_eq, ← M.intrinsic_eq]

end Lefschetz

end Shift

end
end CommutingLifts
