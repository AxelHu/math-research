module

public import FourAlgebra.Blocks

@[expose] public section

/-!
# Integral block commutators at unequal exponents

The upper blocks of the fixed operator have prescribed depths. The
reverse direction of any homomorphism costs the difference of exponents,
which prevents an intermediate site from changing a leading coefficient.
-/

namespace FourAlgebra

open Matrix

variable {n : ℕ}

def Deep {R : Type} [AddCommGroup R] (d : ℕ) (x : R) : Prop :=
  ∃ y : R, x = ((2 : ℤ) ^ d) • y

section

variable {R : Type} [Ring R] {x y : R} {d b : ℕ}

theorem Deep.weaken (hx : Deep d x) (h : b ≤ d) : Deep b x := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨((2 : ℤ) ^ (d - b)) • w, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le h]

theorem Deep.mul (hx : Deep d x) (y : R) : Deep d (x * y) := by
  obtain ⟨w, rfl⟩ := hx
  exact ⟨w * y, smul_mul_assoc _ _ _⟩

theorem Deep.left (hy : Deep d y) (x : R) : Deep d (x * y) := by
  obtain ⟨w, rfl⟩ := hy
  exact ⟨x * w, mul_smul_comm _ _ _⟩

theorem Deep.product (hx : Deep d x) (hy : Deep b y) : Deep (d+b) (x * y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨u*v, ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]

theorem Deep.sub (hx : Deep d x) (hy : Deep d y) : Deep d (x - y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u - v, (smul_sub _ _ _).symm⟩

theorem Deep.add (hx : Deep d x) (hy : Deep d y) : Deep d (x + y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u + v, (smul_add _ _ _).symm⟩

theorem Deep.zero (d : ℕ) : Deep d (0 : R) :=
  ⟨0, (smul_zero _).symm⟩

theorem Deep.sum {I : Type} (f : I → R) (s : Finset I)
    (h : ∀ k ∈ s, Deep d (f k)) : Deep d (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Deep.zero d : Deep d (0 : R))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun k hk => h k (by simp [hk]))

end

/-- Integer lifts in the upward direction have all the required factors
of two. The source and target are ordered by their exponents. -/
def Compatible (T : System n) : Prop :=
  ∀ i j : Site, j < i → Deep (height i - height j) (T i j)

structure Shape (U : Site → Site → Mat n) (M : System n) : Prop where
  lower (i j : Site) : j < i → Deep (height i - height j + depth j i) (M i j)
  diag (i : Site) : M i i = rot n
  upper (i j : Site) : i < j →
    M i j = ((2 : ℤ) ^ depth i j) • twice (U i j)

variable {T M : System n} {U : Site → Site → Mat n}

theorem Shape.upper_deep (hM : Shape U M) {i j : Site} (hij : i < j) :
    Deep (depth i j) (M i j) := ⟨_, hM.upper i j hij⟩

private theorem crossDepth (hT : Compatible T) (hM : Shape U M)
    {i j k : Site} (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) :
    Deep (depth i j + 1) (T i k * M k j - M i k * T k j) := by
  have hv : i.val < j.val := hij
  rcases lt_or_gt_of_ne hki with hk | hk
  · have hk' : k.val < i.val := hk
    have h₁ : depth i j + 1 ≤ height i - height k + depth k j := by
      unfold depth height
      omega
    have h₂ : depth i j + 1 ≤ height i - height k + depth k i := by
      unfold depth height
      omega
    exact (((hT i k hk).product (hM.upper_deep (lt_trans hk hij))).weaken h₁).sub
      (((hM.lower i k hk).weaken h₂).mul _)
  rcases lt_or_gt_of_ne hkj with hl | hl
  · have hk' : i.val < k.val := hk
    have hl' : k.val < j.val := hl
    have h₁ : depth i j + 1 ≤ depth k j := by unfold depth; omega
    have h₂ : depth i j + 1 ≤ depth i k := by unfold depth; omega
    exact (((hM.upper_deep hl).weaken h₁).left _).sub
      (((hM.upper_deep hk).weaken h₂).mul _)
  · have hl' : j.val < k.val := hl
    have h₁ : depth i j + 1 ≤ height k - height j + depth j k := by
      unfold depth height
      omega
    have h₂ : depth i j + 1 ≤ depth i k + (height k - height j) := by
      unfold depth height
      omega
    exact (((hM.lower k j hl).weaken h₁).left _).sub
      (((hM.upper_deep (lt_trans hij hl)).product (hT k j hl)).weaken h₂)

private theorem split_sites {R : Type} [AddCommGroup R] (f : Site → R)
    {i j : Site} (h : i < j) :
    ∑ k, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [add_assoc, Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i from by
    simp [ne_of_gt h]), Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- The residue after the two endpoint contributions has strictly
greater depth. All inner coordinates remain integral. -/
theorem leading (hT : Compatible T) (hM : Shape U M)
    {i j : Site} (hij : i < j) :
    ∃ Z : Mat n,
      pick ((T * M - M * T) i j) =
        ((2 : ℤ) ^ depth i j) •
          (pick (T i i) * U i j - U i j * pick (T j j)) +
        ((2 : ℤ) ^ (depth i j + 1)) • Z := by
  let f : Site → Block n := fun k => T i k * M k j - M i k * T k j
  have hd : Deep (depth i j + 1) (∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
    refine Deep.sum _ _ fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    exact crossDepth hT hM hij hk.2.1 hk.1
  obtain ⟨W, hW⟩ := hd
  refine ⟨pick W, ?_⟩
  have hsum : (T * M - M * T) i j = ∑ k, f k := by
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  rw [hsum, split_sites f hij, hW, pick_add, pick_smul]
  congr 1
  simp only [f, hM.diag, hM.upper i j hij, pick_add, pick_sub, Matrix.smul_mul,
    Matrix.mul_smul, pick_smul, pick_mul_twice, pick_twice_mul, pick_rot, smul_sub]
  abel

/-- The integral diagonal adjoint equation modulo the relevant cyclic order,
after moving the sign matrix to the transpose. -/
def SymplecticDiagonal (H : Mat n) (T : System n) : Prop :=
  ∀ i, Deep (height i) (signedTranspose (T i i) * twice H +
    twice H * T i i - twice H)

def extract (T : System n) (i : Site) : Bin n := binary (pick (T i i))

theorem extract_adjoint {H : Mat n} (hT : SymplecticDiagonal H T) (i : Site) :
    (extract T i)ᵀ * binary H + binary H * extract T i = binary H := by
  have h := (hT i).weaken (show 1 ≤ height i by unfold height; omega)
  obtain ⟨W, hW⟩ := h
  have hp := congrArg pick hW
  have ht : pick (twice H) = H := by simp [pick, twice]
  simp only [pick_sub, pick_add, pick_mul_twice, pick_twice_mul, pick_signedTranspose,
    ht, pick_smul, pow_one] at hp
  have hb := congrArg binary hp
  simp only [binary_sub, binary_add, binary_mul, binary_transpose] at hb
  have hz : binary ((2 : ℤ) • pick W) = 0 := by
    ext a b
    change (((2 : ℤ) • pick W) a b : ZMod 2) = 0
    rw [Matrix.smul_apply, zsmul_eq_mul, Int.cast_mul]
    simp [show (2 : ZMod 2) = 0 from rfl]
  rw [hz] at hb
  exact sub_eq_zero.mp hb

end FourAlgebra
