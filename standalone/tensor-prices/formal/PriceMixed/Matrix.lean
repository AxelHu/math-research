module
public import PriceMixed.Charge
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Scalar minors on vector-valued slots

Both row and column sets are actual finite subsets. We take as input
the scalar bijectivity supplied by Minor.mulVec_bijective in PriceSplit.
The lifting to every test space and the column shifts are constructed
here. No choices of bases in the test spaces are needed.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset Matrix
open scoped BigOperators

variable {I J R K W : Type*} [Field K] [AddCommGroup W] [Module K W]

section Lift

variable [Fintype I]

/-- Scalar multiplication of a vector of module elements by a matrix. -/
def act (A : Matrix J I K) : (I → W) →+ (J → W) where
  toFun x j := ∑ i, A j i • x i
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp [smul_add, sum_add_distrib]

theorem act_apply (A : Matrix J I K) (x : I → W) (j : J) :
    act A x j = ∑ i, A j i • x i := rfl

theorem act_one [DecidableEq I] (x : I → W) :
    act (1 : Matrix I I K) x = x := by
  ext i
  simp [act_apply, Matrix.one_apply, ite_smul]

theorem act_mul [Fintype J] (B : Matrix R J K) (A : Matrix J I K) (x : I → W) :
    act (B * A) x = act B (act A x) := by
  ext r
  simp only [act_apply, Matrix.mul_apply, sum_smul, smul_sum, mul_smul]
  rw [sum_comm]

/-- The inverse scalar matrix, allowing different row and column types. -/
theorem scalar_inverse [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix J I K} (h : Function.Bijective A.mulVec) :
    ∃ B : Matrix I J K, A * B = 1 ∧ B * A = 1 := by
  choose v hv using fun j : J => h.2 (Pi.single j 1)
  let B := Matrix.of fun i j => v j i
  have hab : A * B = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one]
    exact hv j
  refine ⟨B, hab, Matrix.ext_of_mulVec_single fun i => h.1 ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hab, Matrix.one_mul, Matrix.one_mulVec]

variable [Fintype J]

/-- Bijectivity on scalar coordinates gives bijectivity on arbitrary
vector-valued coordinates. -/
theorem act_bijective {A : Matrix J I K} (h : Function.Bijective A.mulVec) :
    Function.Bijective (act (W := W) A) := by
  classical
  obtain ⟨B, hab, hba⟩ := scalar_inverse h
  constructor
  · intro x y he
    have ht := congrArg (act B) he
    rwa [← act_mul, ← act_mul, hba, act_one, act_one] at ht
  · intro y
    exact ⟨act B y, by rw [← act_mul, hab, act_one]⟩

def lifted {A : Matrix J I K} (h : Function.Bijective A.mulVec) : (I → W) ≃+ (J → W) :=
  AddEquiv.ofBijective (act A) (act_bijective h)

end Lift

section Minors

variable [DecidableEq I]

/-- Include the selected coordinates and set the other slots to zero. -/
def pad (S : Finset I) : (S → W) →+ (I → W) where
  toFun x i := if hi : i ∈ S then x ⟨i, hi⟩ else 0
  map_zero' := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  map_add' := by intro x y; ext i; by_cases hi : i ∈ S <;> simp [hi]

theorem pad_mem {S : Finset I} (x : S → W) (i : S) : pad S x i.val = x i := by
  simp [pad, i.property]

theorem pad_out {S : Finset I} (x : S → W) {i : I} (hi : i ∉ S) : pad S x i = 0 := by
  simp [pad, hi]

/-- A rectangular submatrix with the induced finite-set index types. -/
def minor (A : Matrix J I K) (R : Finset J) (S : Finset I) : Matrix R S K :=
  A.submatrix Subtype.val Subtype.val

theorem restrict_act [Fintype I] (A : Matrix J I K) (R : Finset J) (S : Finset I)
    (x : S → W) (j : R) :
    act A (pad S x) j.val = act (minor A R S) x j := by
  rw [act_apply, ← sum_subset (subset_univ S)
    (fun i _ hi => by rw [pad_out x hi, smul_zero])]
  rw [← sum_attach]
  exact sum_congr rfl fun i _ => by rw [pad_mem]; rfl

/-- Parameterizing the increments by their outputs on the selected
rows avoids any identification of row indices with column indices. -/
def increment {A : Matrix J I K} {R : Finset J} {S : Finset I}
    (h : Function.Bijective (minor A R S).mulVec) : (R → W) →+ (I → W) :=
  (pad S).comp (lifted h).symm.toAddMonoidHom

theorem increment_on [Fintype I] [Fintype J] {A : Matrix J I K} {R : Finset J}
    {S : Finset I} (ha : Function.Bijective A.mulVec)
    (h : Function.Bijective (minor A R S).mulVec) (x : R → W) (j : R) :
    lifted ha (increment h x) j.val = x j := by
  change act A (pad S ((lifted h).symm x)) j.val = _
  rw [restrict_act A R]
  exact congrFun ((lifted h).apply_symm_apply x) j

theorem columns_of_minors [Fintype I] [Fintype J] {A : Matrix J I K}
    {R : Finset J} {S S' : Finset I}
    (ha : Function.Bijective A.mulVec) (hd : Disjoint S S')
    (h : Function.Bijective (minor A R S).mulVec)
    (h' : Function.Bijective (minor A R S').mulVec) :
    Columns (lifted (W := W) ha) (Function.Embedding.subtype (· ∈ R))
      (increment h) (increment h') := by
  constructor
  · intro i
    by_cases hi : i ∈ S
    · right
      exact fun v => pad_out ((lifted h').symm v) (disjoint_left.mp hd hi)
    · left
      exact fun u => pad_out ((lifted h).symm u) hi
  · change Function.Bijective (fun x : R → W => fun j : R => lifted ha (increment h x) j.val)
    simp only [increment_on]
    exact Function.bijective_id
  · change Function.Bijective (fun x : R → W => fun j : R => lifted ha (increment h' x) j.val)
    simp only [increment_on]
    exact Function.bijective_id

end Minors

end
end PhasePrices.Mixed
