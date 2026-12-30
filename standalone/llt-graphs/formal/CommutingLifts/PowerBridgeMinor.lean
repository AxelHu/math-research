module
public import CommutingLifts.PowerBridgeTranslate
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Annihilation and the bilinear relation from the actual rank-one equations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Corner

variable {R ι κ : Type*} [CommRing R]

/-- The scalars which send p to J. -/
def kill (J : Ideal R) (p : R) : Ideal R where
  carrier := {r | r*p ∈ J}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x+y)*p ∈ J
    rw [add_mul]
    exact J.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change (c*x)*p ∈ J
    rw [mul_assoc]
    exact J.mul_mem_left c hx

theorem by_generators (f : ι → R) (J : Ideal R) (p w : R)
    (hw : w ∈ Ideal.span (Set.range f))
    (h : ∀ i, ∃ n : ℕ, (f i)^n * p ∈ J) :
    ∃ n : ℕ, w^n * p ∈ J := by
  have he : Ideal.span (Set.range f) ≤ (kill J p).radical := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_radical_iff.mpr (h i)
  exact Ideal.mem_radical_iff.mp (he hw)

theorem cancel_power (J : Ideal R) (w : R)
    (hw : ∀ a, w*a ∈ J → a ∈ J) (p : R) (n : ℕ) (hn : w^n * p ∈ J) : p ∈ J := by
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hn
    exact ih (hw _ hn)

variable [Fintype ι] [Fintype κ] (M : ι → κ → R) (u : ι → R) (v : κ → R)

def rankOne (A : ι → κ → R) : Prop :=
  ∀ i j a b, A i j * A a b = A i b * A a j

def row (j : κ) := ∑ a, u a * M a j

def col (i : ι) := ∑ b, M i b * v b

def phi := ∑ b, row M u b * v b

theorem phi_col : phi M u v = ∑ i, u i * col M v i := by
  unfold phi row col
  simp_rw [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

omit [Fintype κ] in
theorem transport (hr : rankOne M) (i : ι) (j b : κ) :
    M i j * row M u b = M i b * row M u j := by
  unfold row
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_left_comm, hr i j a b, mul_left_comm]

theorem product (hr : rankOne M) (i : ι) (j : κ) :
    M i j * phi M u v = row M u j * col M v i := by
  unfold phi col
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro b _
  rw [← mul_assoc, transport M u hr, mul_comm (M i b), mul_assoc]

theorem multiple (hr : rankOne M) (p : R)
    (hp : p ∈ Ideal.span (Set.range (row M u))) (i : ι) (j : κ) :
    ∃ c, M i j * p = row M u j * c := by
  obtain ⟨w, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  refine ⟨∑ b, w b * M i b, ?_⟩
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_left_comm, transport M u hr, mul_left_comm (row M u j), mul_comm (M i b)]

end Corner

end PowerBridge

end
end CommutingLifts
