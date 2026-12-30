module
public import CommutingLifts.CommutingLeavesReconstruct
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Compressing the support of the entire family of Steinberg series modulo p squared
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Lengths

variable {p : ℕ}

def step (p h : ℕ) := 2 * (p^h - 1)
def D (p : ℕ) := 2 * (p-1)
def B (p : ℕ) := D p + 1

/-- Exactly the possible powers of z in A_{p,k}. Each step adds the
new geometric series and, for k ≥ 2, the preceding two-term factor. -/
def occurs (p : ℕ) : ℕ → ℕ → Prop
  | 0, _ => False
  | 1, n => ∃ u, n = D p * u
  | k+2, n => ∃ r u b, occurs p (k+1) r ∧ b ≤ 1 ∧
        n = r + step p (k+2) * u + (step p (k+1) + 1) * b

def shortForm (p n : ℕ) : Prop :=
  ∃ u b r, b ≤ 1 ∧ n = D p*u + B p*b + p^2*r

theorem reduce_geometric (hp : 1 < p) (k : ℕ) :
    step p (k+2) = D p*(p+1) + p^2*(2*(p^k-1)) := by
  have h1 : 1 ≤ p := hp.le.trans' (by decide)
  have hk := Nat.one_le_pow k p (by omega)
  have hq := Nat.one_le_pow (k+2) p (by omega)
  unfold step D
  zify [h1, hk, hq]
  rw [pow_add]
  ring

theorem reduce_single (hp : 1 < p) (k : ℕ) :
    step p (k+2)+1 = D p*p + B p + p^2*(2*(p^k-1)) := by
  rw [reduce_geometric hp, mul_add, mul_one, B]
  omega

theorem reduce_pair (hp : 1 < p) (k : ℕ) :
    B p + (step p (k+2)+1) = D p + p^2*(2*p^k) := by
  have hq := Nat.one_le_pow (k+2) p (by omega)
  unfold B step
  zify [hq]
  rw [pow_add]
  ring

theorem shortForm.den (hp : 1 < p) {n : ℕ} (hn : shortForm p n) (k v : ℕ) :
    shortForm p (n + step p (k+2) * v) := by
  obtain ⟨u,b,r,hb,rfl⟩ := hn
  refine ⟨u+(p+1)*v,b,r+2*(p^k-1)*v,hb,?_⟩
  rw [reduce_geometric hp]
  ring

theorem shortForm.num (hp : 1 < p) {n : ℕ} (hn : shortForm p n) (k : ℕ) :
    shortForm p (n + (step p (k+2)+1)) := by
  obtain ⟨u,b,r,hb,rfl⟩ := hn
  rcases Nat.eq_zero_or_pos b with h|h
  · subst b
    refine ⟨u+p,1,r+2*(p^k-1),le_rfl,?_⟩
    rw [reduce_single hp]
    ring
  · have e : b = 1 := by omega
    subst b
    refine ⟨u+1,0,r+2*p^k,by decide,?_⟩
    rw [mul_one, mul_zero, mul_add (D p), mul_one, mul_add (p^2)]
    have := reduce_pair hp k
    omega

theorem compressed (hp : 1 < p) (k : ℕ) {n : ℕ} (hn : occurs p (k+2) n) :
    shortForm p n := by
  induction k generalizing n with
  | zero =>
    obtain ⟨r,v,b,hr,hb,rfl⟩ := hn
    obtain ⟨u,rfl⟩ := hr
    have h : shortForm p (D p*u + B p*b) := ⟨u,b,0,hb,by simp⟩
    rw [add_right_comm, show step p (0+1) + 1 = B p by simp [step,B,D]]
    exact h.den hp 0 v
  | succ k ih =>
    obtain ⟨r,v,b,hr,hb,rfl⟩ := hn
    have he := (ih hr).den hp (k+1) v
    rcases Nat.eq_zero_or_pos b with h|h
    · simpa [h] using he
    · have e : b = 1 := by omega
      rw [e,mul_one]
      exact he.num hp k

end Lengths

end CommutingLeaves

end
end CommutingLifts
