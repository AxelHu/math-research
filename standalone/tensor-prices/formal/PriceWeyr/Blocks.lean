module

public import PriceWeyr.Tests

/-!
# The free monoid of elementary divisors

An input records the multiplicities of primary blocks of exponent j+1
as a finitely supported natural array. Addition is direct sum. The Weyr
heights, their inverse, and the primary cumulative counts below are all
evaluated on these explicit arrays.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Blocks

variable {Q : Type*}

/-- Multiplicity at (q,j) counts blocks of exponent j+1. -/
abbrev Family (Q : Type*) := (Q × ℕ) →₀ ℕ

def heights : Family Q →+ ((Q × ℕ) →₀ ℤ) :=
  Finsupp.liftAddHom fun i =>
    { toFun := fun n => n • column i.1 i.2
      map_zero' := zero_smul _ _
      map_add' := fun m n => add_smul m n _ }

theorem heights_single (q : Q) (j n : ℕ) :
    heights (Finsupp.single (q,j) n) = n • column q j := by
  rw [heights, Finsupp.liftAddHom_apply_single]
  rfl

theorem heights_sum (x : Family Q) :
    heights x = ∑ i ∈ x.support, x i • column i.1 i.2 := by
  rw [heights, Finsupp.liftAddHom_apply]
  rfl

theorem entry (q : Q) (j k : ℕ) :
    column q j (q,k) = if k < j+1 then (1 : ℤ) else 0 := by
  classical
  rw [column, sum_apply]
  simp [Finsupp.single_apply, Finset.sum_ite_eq]

theorem other {q r : Q} (hne : q ≠ r) (j k : ℕ) : column q j (r,k) = 0 := by
  classical
  rw [column, sum_apply]
  simp [hne]

private theorem col_nonneg (q : Q) (j : ℕ) (i : Q × ℕ) : 0 ≤ column q j i := by
  obtain ⟨r,k⟩ := i
  by_cases he : q = r
  · subst r
    rw [entry]
    split <;> norm_num
  · rw [other he]

private theorem col_antitone (q r : Q) (j : ℕ) :
    Antitone fun k => column q j (r,k) := by
  intro k l hkl
  dsimp only
  by_cases he : q = r
  · subst r
    rw [entry, entry]
    split_ifs <;> omega
  · rw [other he, other he]

theorem columns : Columns (heights (Q := Q)) := by
  constructor
  · intro q j
    exact ⟨Finsupp.single (q,j) 1, by rw [heights_single,one_smul]⟩
  · intro x i
    rw [heights_sum, sum_apply]
    apply Finset.sum_nonneg
    intro j _
    rw [smul_apply, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (col_nonneg _ _ _)
  · intro x q k l hkl
    dsimp only
    rw [heights_sum, sum_apply, sum_apply]
    apply Finset.sum_le_sum
    intro i _
    rw [smul_apply, smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (col_antitone _ _ _ hkl) (Nat.cast_nonneg _)

/-- Recover the multiplicity in one difference of successive heights. -/
theorem inverse (x : Family Q) (q : Q) (j : ℕ) :
    heights x (q,j) - heights x (q,j+1) = (x (q,j) : ℤ) := by
  classical
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i n x _ _ ih =>
    obtain ⟨r,k⟩ := i
    rw [map_add, heights_single, add_apply, add_apply, add_sub_add_comm, ih,
      add_apply, Nat.cast_add, smul_apply, smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    by_cases he : r = q
    · subst r
      rw [entry, entry]
      simp only [Finsupp.single_apply, Prod.mk.injEq, true_and]
      split_ifs <;> simp <;> omega
    · simp [other he, he]

theorem injective : Function.Injective (heights (Q := Q)) := by
  intro x y he
  ext ⟨q,j⟩
  have h := inverse x q j
  rw [he, inverse] at h
  exact_mod_cast h.symm

theorem size (δ : Q → ℕ) (x : Family Q) :
    pair (degree (weights δ)) (heights x) = ∑ i ∈ x.support, (x i : ℝ) * (lengths δ i : ℝ) := by
  rw [heights_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul, nsmul_eq_mul, column_size]
  simp [lengths]

theorem count_column (q : Q) (k j : ℕ) :
    cumulative (column q k) q j = (min j (k+1) : ℕ) := by
  have hset : {l ∈ Finset.range j | l < k+1} = Finset.range (min j (k+1)) := by
    ext l
    simp [lt_min_iff]
  simp only [cumulative,entry,Finset.sum_boole,hset,Finset.card_range]

theorem count [DecidableEq Q] (x : Family Q) (q : Q) (j : ℕ) :
    cumulative (heights x) q j =
      ∑ i ∈ x.support, if i.1 = q then (x i : ℤ) * (min j (i.2 + 1) : ℕ) else 0 := by
  rw [cumulative, heights_sum]
  simp only [sum_apply, smul_apply, nsmul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i.1 = q
  · rw [ite_eq_left he, ← Finset.mul_sum, he]
    exact congrArg ((x i : ℤ) * ·) (count_column q i.2 j)
  · simp [he, other he]

end PhasePrices.Weyr.Blocks
