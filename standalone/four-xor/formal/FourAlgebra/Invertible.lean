module

public import FourAlgebra.Pairing

@[expose] public section

/-!
# Invertibility at the mixed cyclic orders

Every off-diagonal transport has one more factor of two than is needed
for descent. On elements of order two the operator is exactly the product
of the four rotations. Both this operator and its sum with the identity
are therefore invertible, with no condition on the random matrices.
-/

namespace FourAlgebra

open Matrix

variable {n : ℕ}

def spins (n : ℕ) : System n := Matrix.diagonal fun _ => rot n

theorem depth_pos (i j : Site) : 0 < depth i j := by
  unfold depth
  omega

theorem split_model (U V : Site → Site → Mat n) :
    ∃ D : System n, Compatible D ∧ model U V = spins n + (2 : ℤ) • D := by
  let D : System n := Matrix.of fun i j =>
    if i = j then 0
    else if i < j then ((2 : ℤ) ^ (depth i j - 1)) • twice (U i j)
    else ((2 : ℤ) ^ (height i - height j + (depth j i - 1))) • twice (V j i)
  refine ⟨D, ?_, ?_⟩
  · intro i j hij
    refine ⟨((2 : ℤ) ^ (depth j i-1)) • twice (V j i), ?_⟩
    simp only [D, Matrix.of_apply, ite_eq_right (ne_of_gt hij),
      ite_eq_right (not_lt_of_ge hij.le), smul_smul, pow_add]
  · apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [model, D, spins]
    simp only [model, D, spins, Matrix.of_apply, ite_eq_right h, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, zero_add]
    split
    · rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (depth_pos i j)]
    · rw [smul_smul, ← pow_succ', Nat.add_assoc, Nat.sub_add_cancel (depth_pos j i)]

theorem eval_add (X Y : System n) (x : Raw n) :
    eval (X + Y) x = eval X x + eval Y x := by
  funext i a
  simp only [eval, Matrix.add_apply, Matrix.add_mulVec, Finset.sum_add_distrib, Pi.add_apply]

theorem eval_scale (X : System n) (x : Raw n) (k : ℤ) :
    eval (k • X) x = k • eval X x := by
  funext i a
  simp only [eval, Matrix.smul_apply, Matrix.smul_mulVec, Pi.smul_apply, Finset.smul_sum]

theorem reduce_add (x y : Raw n) : reduce (x+y) = reduce x + reduce y := by
  funext i a r
  simp [reduce]

theorem eval_spins (x : Raw n) (i : Site) (a : Side) :
    eval (spins n) x i a = if a = 0 then -x i 1 else x i 0 - x i 1 := by
  unfold eval spins
  rw [Finset.sum_eq_single i]
  · fin_cases a <;> simp [rot, sub_eq_add_neg, Matrix.neg_mulVec]
  · intro j _ hj
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · simp

theorem two_torsion {U V : Site → Site → Mat n} {g : Operator n}
    (hg : Represents (model U V) g) {x : Space n} (hx : x + x = 0)
    (i : Site) (a : Side) :
    g x i a = if a = 0 then -x i 1 else x i 0 - x i 1 := by
  obtain ⟨D, hd, hm⟩ := split_model U V
  obtain ⟨d, hD⟩ := hd.realize
  have h : g x = reduce (eval (spins n) (rep x)) := by
    have he := hg (rep x)
    rw [hm, eval_add, eval_scale, reduce_add, reduce_smul, hD, reduce_rep,
      two_smul, ← map_add, hx, map_zero, add_zero] at he
    exact he.symm
  rw [h]
  funext r
  simp only [reduce, eval_spins]
  split <;> simp [rep]

theorem killed (x : Space n) : (2^10 : ℕ) • x = 0 := by
  funext i a r
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul]
  have h : ((2 ^ 10 : ℕ) : RingAt i) = 0 := by
    have hh : height i ≤ 10 := by unfold height; omega
    rw [← Nat.add_sub_of_le hh, pow_add, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [h, zero_mul]
  rfl

theorem bijective_of_two (g : Operator n)
    (h : ∀ x, x+x = 0 → g x = 0 → x = 0) : Function.Bijective g := by
  have he (k : ℕ) (x : Space n) (hg : g x = 0) (hx : (2^k : ℕ) • x = 0) : x = 0 := by
    induction k generalizing x with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ, mul_smul, two_smul] at hx
      exact h x (ih _ (by rw [map_add, hg, add_zero]) hx) hg
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  exact sub_eq_zero.mp (he 10 (x-y) (by rw [map_sub, hxy, sub_self]) (killed _))

theorem model_bijective {U V : Site → Site → Mat n} {g : Operator n}
    (hg : Represents (model U V) g) :
    Function.Bijective g ∧ Function.Bijective (AddMonoidHom.id (Space n) + g) := by
  constructor
  · apply bijective_of_two
    intro x hx he
    funext i a
    have h₀ := two_torsion hg hx i 0
    have h₁ := two_torsion hg hx i 1
    rw [he] at h₀ h₁
    simp at h₀ h₁
    rw [h₀, sub_zero] at h₁
    fin_cases a <;> first | exact h₀ | exact h₁.symm
  · apply bijective_of_two
    intro x hx he
    funext i a
    have h₀ := congrFun (congrFun he i) 0
    have h₁ := congrFun (congrFun he i) 1
    simp only [AddMonoidHom.add_apply, AddMonoidHom.id_apply, Pi.add_apply,
      two_torsion hg hx, Pi.zero_apply] at h₀ h₁
    simp at h₀ h₁
    rw [h₁, zero_add, neg_eq_zero] at h₀
    fin_cases a <;> first | exact h₀ | exact h₁

end FourAlgebra
