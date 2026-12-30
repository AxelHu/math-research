module

public import FourAlgebra.Leading

@[expose] public section

/-!
# Integer lifts for homomorphisms of the mixed cyclic group

An integer representative acts on unrestricted integral vectors before
entrywise reduction. In this formulation composition of representatives
is ordinary matrix multiplication, including at unequal cyclic orders.
-/

namespace FourAlgebra

open Matrix

abbrev Raw (n : ℕ) := Site → Side → Fin n → ℤ
abbrev Space (n : ℕ) := (i : Site) → Side → Fin n → ZMod (2 ^ height i)
abbrev Operator (n : ℕ) := Space n →+ Space n

variable {n : ℕ}

def reduce (x : Raw n) : Space n := fun i a r => x i a r

def eval (T : System n) (x : Raw n) : Raw n :=
  fun i a => ∑ j, ∑ b, (T i j a b) *ᵥ x j b

def input (j : Site) (b : Side) (x : Fin n → ℤ) : Raw n :=
  Pi.single j (Pi.single b x)

theorem eval_input (T : System n) (i j : Site) (a b : Side) (x : Fin n → ℤ) :
    eval T (input j b x) i a = T i j a b *ᵥ x := by
  unfold eval input
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, Finset.sum_eq_single b]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem eval_mul (X Y : System n) (x : Raw n) :
    eval (X * Y) x = eval X (eval Y x) := by
  funext i a
  simp only [eval, Matrix.mul_apply, Matrix.sum_apply, Matrix.sum_mulVec,
    Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem eval_sub (X Y : System n) (x : Raw n) :
    eval (X - Y) x = eval X x - eval Y x := by
  funext i a
  simp only [eval, Matrix.sub_apply, Matrix.sub_mulVec, Finset.sum_sub_distrib, Pi.sub_apply]

theorem reduce_sub (x y : Raw n) : reduce (x-y) = reduce x - reduce y := by
  funext i a r
  simp [reduce]

def Represents (T : System n) (f : Operator n) : Prop :=
  ∀ x, reduce (eval T x) = f (reduce x)

variable {T M : System n} {f g : Operator n}

theorem Represents.comp (hf : Represents T f) (hg : Represents M g) :
    Represents (T * M) (f.comp g) := by
  intro x
  rw [eval_mul, hf, hg]
  rfl

theorem Represents.sub (hf : Represents T f) (hg : Represents M g) :
    Represents (T - M) (f - g) := by
  intro x
  rw [eval_sub, reduce_sub, hf, hg]
  rfl

theorem Represents.comm (hf : Represents T f) (hg : Represents M g) :
    Represents (T * M - M * T) (f.comp g - g.comp f) :=
  (hf.comp hg).sub (hg.comp hf)

def basis (j : Site) (b : Side) (s : Fin n) : Raw n :=
  input j b (Pi.single s 1)

theorem eval_basis (T : System n) (i j : Site) (a b : Side) (r s : Fin n) :
    eval T (basis j b s) i a r = T i j a b r s := by
  rw [basis, eval_input, Matrix.mulVec_single_one]
  rfl

theorem eval_smul (T : System n) (k : ℤ) (x : Raw n) :
    eval T (k • x) = k • eval T x := by
  funext i a
  simp only [eval, Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum]

theorem reduce_smul (k : ℤ) (x : Raw n) :
    reduce (k • x) = k • reduce x := by
  funext i a r
  simp only [reduce, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_id]

theorem reduce_basis_zero (j : Site) (b : Side) (s : Fin n) :
    reduce (((2 : ℤ) ^ height j) • basis j b s) = 0 := by
  rw [reduce_smul]
  funext i a r
  by_cases hi : i = j
  · subst i
    have h0 : ((2 : ℤ) ^ height j : ℤ) = ((2 ^ height j : ℕ) : ℤ) := by simp
    rw [h0]
    simp only [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul, Int.cast_natCast]
    rw [ZMod.natCast_self, zero_mul]
  · simp [reduce, basis, input, Pi.single_eq_of_ne hi]

theorem deep_block {d : ℕ} {X : Block n}
    (h : ∀ a b r s, (2 : ℤ) ^ d ∣ X a b r s) : Deep d X := by
  choose z hz using h
  refine ⟨Matrix.of fun a b => Matrix.of fun r s => z a b r s, ?_⟩
  ext a b r s
  simp only [Matrix.smul_apply, Matrix.of_apply, zsmul_eq_mul]
  exact hz a b r s

theorem Represents.compatible (hf : Represents T f) : Compatible T := by
  intro i j hij
  refine deep_block fun a b r s => ?_
  have h := hf (((2 : ℤ) ^ height j) • basis j b s)
  rw [reduce_basis_zero, map_zero, eval_smul] at h
  have he := congrFun (congrFun (congrFun h i) a) r
  simp only [reduce, Pi.zero_apply, Pi.smul_apply, zsmul_eq_mul, eval_basis,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow] at he
  have hv : j.val < i.val := hij
  have hji : height j ≤ height i := by unfold height; omega
  rw [← Nat.add_sub_of_le hji, pow_add] at he
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0))).mp he

theorem expand (x : Raw n) :
    reduce x = ∑ j, ∑ b, ∑ s, x j b s • reduce (basis j b s) := by
  funext i a r
  simp only [Finset.sum_apply, Pi.smul_apply, reduce, basis, input]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs
        simp [Pi.single_eq_of_ne (Ne.symm hs)]
      · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

/-- Every additive endomorphism on the finite group admits such a matrix.
The chosen representative uses one ordinary integer lift per coefficient. -/
theorem exists_lift (f : Operator n) : ∃ T : System n, Represents T f := by
  let T : System n := Matrix.of fun i j => Matrix.of fun a b =>
    Matrix.of fun r s => (f (reduce (basis j b s)) i a r).cast
  refine ⟨T, fun x => ?_⟩
  rw [expand x]
  simp only [map_sum, map_zsmul]
  funext i a r
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [reduce, eval, Finset.sum_apply, Matrix.mulVec, dotProduct, T,
    Matrix.of_apply, Int.cast_sum, Int.cast_mul, ZMod.intCast_zmod_cast,
    zsmul_eq_mul, mul_comm]

end FourAlgebra
