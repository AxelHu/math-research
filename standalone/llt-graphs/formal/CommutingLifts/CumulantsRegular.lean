module
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Exactness from annihilators along a regular sequence
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
/-!
The convention is that V (i+1) is the term of cohomological degree i.
The degree -1 differential is zero.  This permits the left endpoint and
all the interior terms to use the very same cocycle equations.
-/

variable {R : Type*} [CommRing R] {V : ℕ → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

structure Cochains (R : Type*) [CommRing R] (V : ℕ → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] where
  d : ∀ i, V i →ₗ[R] V (i + 1)
  zero : d 0 = 0
  dd : ∀ i v, d (i + 1) (d i v) = 0

namespace Cochains

/-- The first k variables generate the submodules J k.
Multiplying by the next one is injective modulo the preceding ones. -/
structure Regular (C : Cochains R V) (s : ℕ) where
  x : ℕ → R
  J : ℕ → (i : ℕ) → Submodule R (V i)
  start : ∀ i, J 0 i = ⊥
  stable : ∀ k i v, v ∈ J k i → C.d i v ∈ J k (i+1)
  step : ∀ k, k < s → ∀ i v,
    v ∈ J (k+1) i ↔ ∃ u, v - x k • u ∈ J k i
  cancel : ∀ k, k < s → ∀ i v, x k • v ∈ J k i → v ∈ J k i

def Killed (C : Cochains R V) (a : R) : Prop :=
  ∀ i (v : V (i+1)), C.d (i+1) v = 0 → ∃ u, a • v = C.d i u

namespace Regular

variable {C : Cochains R V} {s : ℕ} (F : Regular C s)

/-- Every cohomology class modulo the first k variables is killed by a. -/
def Annihilated (k : ℕ) (a : R) : Prop :=
  ∀ i (v : V (i+1)), C.d (i+1) v ∈ F.J k (i+2) →
    ∃ u, a • v - C.d i u ∈ F.J k (i+1)

theorem descend {a : R} (h : C.Killed a) : F.Annihilated 0 a := by
  intro i v hv
  rw [F.start, Submodule.mem_bot] at hv
  obtain ⟨u, hu⟩ := h i v hv
  exact ⟨u, by rw [hu, sub_self]; exact (F.J 0 _).zero_mem⟩

/-- Passing to the next quotient only requires squaring the annihilator.
This is the connecting-morphism argument on representatives. -/
theorem square {k : ℕ} (hk : k < s) {a : R} (h : F.Annihilated k a) :
    F.Annihilated (k+1) (a*a) := by
  intro i v hv
  obtain ⟨w, hw⟩ := (F.step k hk (i+2) _).mp hv
  have hw' := F.stable k (i+2) _ hw
  rw [map_sub, C.dd, map_smul, zero_sub, Submodule.neg_mem_iff] at hw'
  obtain ⟨b, hb⟩ := h (i+1) w (F.cancel k hk _ _ hw')
  have hcycle : C.d (i+1) (a • v - F.x k • b) ∈ F.J k (i+2) := by
    have hsum := (F.J k (i+2)).add_mem ((F.J k _).smul_mem a hw)
      ((F.J k _).smul_mem (F.x k) hb)
    rwa [smul_sub, smul_sub, smul_comm a (F.x k), sub_add_sub_cancel,
      ← map_smul, ← map_smul, ← map_sub] at hsum
  obtain ⟨u, hu⟩ := h i _ hcycle
  refine ⟨u, (F.step k hk _ _).mpr ⟨a • b, ?_⟩⟩
  rwa [smul_sub, smul_comm a (F.x k), ← mul_smul, sub_right_comm] at hu


theorem some_power {a : R} (h : ∃ n : ℕ, C.Killed (a^n)) (k : ℕ) (hk : k ≤ s) :
    ∃ n : ℕ, F.Annihilated k (a^n) := by
  induction k with
  | zero =>
    obtain ⟨n, hn⟩ := h
    exact ⟨n, F.descend hn⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih (by omega)
    exact ⟨n+n, by rw [pow_add]; exact F.square hk hn⟩

def ExactAt (k i : ℕ) : Prop :=
  ∀ v : V (i+1), C.d (i+1) v ∈ F.J k (i+2) →
    ∃ u, v - C.d i u ∈ F.J k (i+1)

/-- Exactness one degree earlier on a hyperplane makes the hyperplane
parameter injective on cohomology in the specified degree. -/
theorem inject {k i : ℕ} (hk : k < s)
    (prev : ∀ j, i = j+1 → F.ExactAt (k+1) j)
    (v : V (i+1)) (u : V i)
    (h : F.x k • v - C.d i u ∈ F.J k (i+1)) :
    ∃ w, v - C.d i w ∈ F.J k (i+1) := by
  cases i with
  | zero =>
    rw [C.zero, LinearMap.zero_apply, sub_zero] at h
    exact ⟨0, by rw [map_zero, sub_zero]; exact F.cancel k hk _ _ h⟩
  | succ i =>
    have hu : C.d (i+1) u ∈ F.J (k+1) (i+2) := by
      apply (F.step k hk _ _).mpr
      exact ⟨v, by rw [← neg_sub]; exact (F.J k _).neg_mem h⟩
    obtain ⟨a, ha⟩ := prev i rfl u hu
    obtain ⟨w, hw⟩ := (F.step k hk _ _).mp ha
    have hd := F.stable k (i+1) _ hw
    rw [map_sub, map_sub, C.dd, sub_zero, map_smul] at hd
    refine ⟨w, F.cancel k hk _ _ ?_⟩
    rw [smul_sub, ← sub_add_sub_cancel _ (C.d (i+1) u)]
    exact (F.J k _).add_mem h hd


/-- In degree i below the number of remaining parameters, every cocycle
is a coboundary. No noetherian hypotheses and no localization are needed. -/
theorem exact_mod
    (kill : ∀ k, k < s → ∃ n : ℕ, C.Killed (F.x k ^ n))
    (i k : ℕ) (h : i + k < s) : F.ExactAt k i := by
  induction i using Nat.strong_induction_on generalizing k with
  | ind i ih =>
    have hk : k < s := by omega
    have prev : ∀ j, i = j+1 → F.ExactAt (k+1) j := by
      intro j hj
      exact ih j (by omega) (k+1) (by omega)
    intro v hv
    obtain ⟨n, hn⟩ := F.some_power (kill k hk) k hk.le
    have hz := hn _ v hv
    clear hn hv
    induction n with
    | zero =>
      rwa [pow_zero, one_smul] at hz
    | succ n recurse =>
      obtain ⟨u, hu⟩ := hz
      rw [pow_succ', mul_smul] at hu
      exact recurse (F.inject hk prev _ u hu)

theorem exact_below
    (kill : ∀ k, k < s → ∃ n : ℕ, C.Killed (F.x k ^ n))
    (i : ℕ) (hi : i < s) (v : V (i+1)) (hv : C.d (i+1) v = 0) :
    ∃ u, v = C.d i u := by
  obtain ⟨u, hu⟩ := F.exact_mod kill i 0 hi v (by rw [hv]; exact (F.J 0 _).zero_mem)
  rw [F.start, Submodule.mem_bot, sub_eq_zero] at hu
  exact ⟨u, hu⟩


end Regular

end Cochains

end Cumulants

end
end CommutingLifts
