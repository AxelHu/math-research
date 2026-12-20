import NoSingleWindow.Position

/-!
Extending a compensation schedule by one mixed radix. Physical
positions and offsets use the whole row length as radix. Start
indices only need the range of the displacement code. Columns
are numbered from zero.
-/
namespace NoSingleWindow

structure Plan where
  width : ℕ
  rows : ℕ
  span : ℕ
  positive : 0 < width
  active : ℕ → Prop
  shift : ℕ → Prop
  start : ℕ → ℕ
  code : ℕ → ℕ
  start_lt : ∀ u, active u → start u < rows
  shift_zero : shift 0
  code_zero : code 0 = 0
  shift_lt : ∀ e, shift e → e < width
  code_lt : ∀ e, shift e → code e < span
  unique : ∀ e f, shift e → shift f → code e = code f → e = f
  fits : ∀ u e, active u → shift e → u+e < width
  moves : ∀ u e, active u → shift e → start (u+e) = start u + code e

namespace Plan

def initial (N M r : ℕ) (hr : r < N) (hm : 0 < M) : Plan where
  width := N
  rows := M
  span := M+r
  positive := by omega
  active u := Active M r u ∧ u+r < N
  shift e := e ≤ r
  start := slot M r
  code e := e
  start_lt _ hu := hu.1
  shift_zero := Nat.zero_le _
  code_zero := rfl
  shift_lt _ he := lt_of_le_of_lt he hr
  code_lt _ he := by omega
  unique _ _ _ _ h := h
  fits u e hu he := by have := hu.2; omega
  moves _ _ hu he := slot_shift hu.1 he

variable (p : Plan)

theorem later {u e : ℕ} (hu : p.active u) (he : p.shift e) (pos : e ≠ 0) :
    p.start u < p.start (u+e) := by
  have hcode : p.code e ≠ 0 := fun h =>
    pos (p.unique e 0 he p.shift_zero (h.trans p.code_zero.symm))
  rw [p.moves u e hu he]
  omega

theorem unique_correction {u v e f d i : ℕ}
    (hu : p.active u) (hv : p.active v) (he : p.shift e) (hf : p.shift f)
    (hu₀ : d * p.start u ≤ i) (hu₁ : i < d * (p.start u + 1))
    (hv₀ : d * p.start v ≤ i) (hv₁ : i < d * (p.start v + 1))
    (hit : u+e = v+f) : u = v ∧ e = f := by
  have same := same_block hu₀ hu₁ hv₀ hv₁
  have h := congrArg p.start hit
  rw [p.moves u e hu he, p.moves v f hv hf, same] at h
  have := p.unique e f he hf (Nat.add_left_cancel h)
  omega

private theorem encode_lt {u e N W : ℕ} (h : u % N + e % N < N)
    (h' : u / N + e / N < W) : u + e < W*N := by
  have a := Nat.mod_add_div u N
  have b := Nat.mod_add_div e N
  have := Nat.mul_le_mul_left N h'
  rw [Nat.mul_succ, Nat.mul_add] at this
  rw [Nat.mul_comm W]
  omega

private theorem encode_inj {u v a b H : ℕ} (hu : u < H) (hv : v < H)
    (eq : u + H * a = v + H * b) : a = b ∧ u = v := by
  rcases lt_trichotomy a b with lt | same | gt
  · have := Nat.mul_le_mul_left H lt
    rw [Nat.mul_succ] at this
    omega
  · subst b
    exact ⟨rfl, Nat.add_right_cancel eq⟩
  · have := Nat.mul_le_mul_left H gt
    rw [Nat.mul_succ] at this
    omega

private theorem split_sum {u e N : ℕ} (h : u % N + e % N < N) :
    (u+e)%N = u%N + e%N ∧ (u+e)/N = u/N + e/N := by
  have a := Nat.mod_add_div u N
  have b := Nat.mod_add_div e N
  have c := Nat.mod_add_div (u+e) N
  suffices (u+e)/N = u/N + e/N ∧ (u+e)%N = u%N + e%N from this.symm
  apply encode_inj (Nat.mod_lt _ (show 0 < N by omega)) h
  rw [Nat.mul_add]
  omega

/-- Lift the plan to slots u+xN, allowing shifts e or e+N. -/
def extend (W Q : ℕ) (h : W+1 < Q) : Plan where
  width := Q*p.width
  rows := p.rows + p.span * W
  span := p.span * 2
  positive := Nat.mul_pos (by omega) p.positive
  active u := p.active (u%p.width) ∧ u/p.width ≤ W
  shift e := p.shift (e%p.width) ∧ e/p.width ≤ 1
  start u := p.start (u%p.width) + p.span * (u/p.width)
  code e := p.code (e%p.width) + p.span * (e/p.width)
  start_lt u hu := by
    exact Nat.add_lt_add_of_lt_of_le (p.start_lt _ hu.1) (Nat.mul_le_mul_left _ hu.2)
  shift_zero := by simp [p.shift_zero]
  code_zero := by simp [p.code_zero]
  shift_lt e he := by
    have h₁ := Nat.mul_le_mul_left p.width (show e/p.width < Q by have := he.2; omega)
    rw [Nat.mul_succ] at h₁
    have h₂ := p.shift_lt _ he.1
    have h₃ := Nat.mod_add_div e p.width
    rw [Nat.mul_comm Q]
    omega
  code_lt e he := by
    have h₁ := Nat.mul_le_mul_left p.span he.2
    have h₂ := p.code_lt _ he.1
    omega
  unique e f he hf eq := by
    obtain ⟨h₁, h₂⟩ := encode_inj (p.code_lt _ he.1) (p.code_lt _ hf.1) eq
    have h₃ := p.unique _ _ he.1 hf.1 h₂
    have h₄ := Nat.mod_add_div e p.width
    rw [h₁, h₃, Nat.mod_add_div] at h₄
    exact h₄.symm
  fits u e hu he := by
    apply encode_lt (p.fits _ _ hu.1 he.1)
    exact lt_of_le_of_lt (Nat.add_le_add hu.2 he.2) h
  moves u e hu he := by
    obtain ⟨h₁, h₂⟩ := split_sum (p.fits _ _ hu.1 he.1)
    rw [h₁, h₂, p.moves _ _ hu.1 he.1, Nat.mul_add]
    omega

end Plan
end NoSingleWindow
