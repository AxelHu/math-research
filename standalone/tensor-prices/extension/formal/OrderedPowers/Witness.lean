module

public import OrderedPowers.Table

@[expose] public section

/-!
# The integral witness for the three blocks of readouts

The witness has zero incidence even after postcomposition by any map of
alphabets. Its signed sum of ordinary representatives of the common low
digit is exactly p.
-/

namespace OrderedPhases.Defect.Digits

variable {p : ℕ} [Fact p.Prime] {Y : Type} [CommGroup Y] [DecidableEq Y] [Fintype Y]
    (v : Digits p Y)

/-- A parametrized list of rows, viewed as an integer multiplicity vector. -/
def histogram (xs : ZMod p → Fin 3 → Y) : (Fin 3 → Y) → ℤ :=
  ∑ t, Pi.single (xs t) (1 : ℤ)

/-- The four families with their prescribed signs. -/
def witness : (Fin 3 → Y) → ℤ :=
  histogram v.first + histogram v.second - (histogram v.third + histogram v.fourth)

omit [CommGroup Y] in
theorem eval_histogram {A : Type*} [AddCommGroup A]
    (q : (Fin 3 → Y) → A) (xs : ZMod p → Fin 3 → Y) :
    eval q (histogram xs) = ∑ t, q (xs t) := by
  simp only [histogram, map_sum, eval_single]

theorem eval_witness {A : Type*} [AddCommGroup A] (q : (Fin 3 → Y) → A) :
    eval q v.witness =
      (∑ t, q (v.first t)) + (∑ t, q (v.second t)) -
      ((∑ t, q (v.third t)) + (∑ t, q (v.fourth t))) := by
  simp only [witness, map_sub, map_add, eval_histogram]

theorem witness_balanced {D : Type} [DecidableEq D] (emb : Y → D) :
    v.witness ∈ relations (fun j x => emb (v.readout j x)) := by
  rw [relations, LinearMap.mem_ker, v.eval_witness]
  apply sub_eq_zero.mpr
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, incidence]
  exact v.column_sum (A := D → ℤ) j (fun y => Pi.single (emb y) (1 : ℤ))

theorem witness_mass :
    ∑ x, v.witness x * ((v.total x).val : ℤ) = (p : ℤ) := by
  let q : (Fin 3 → Y) → ℤ := fun x => (v.total x).val
  have he : eval q v.witness = ∑ x, v.witness x * ((v.total x).val : ℤ) := by
    simp only [eval_apply, q, zsmul_eq_mul, Int.cast_id]
  rw [← he, v.eval_witness]
  simp only [q, v.total_first, v.total_second, v.total_third, v.total_fourth, ZMod.val_one, ZMod.val_zero]
  simp [ZMod.card]

theorem witness_mass_not_dvd :
    ¬(p : ℤ)^2 ∣ ∑ x, v.witness x * ((v.total x).val : ℤ) := by
  have hp : p.Prime := Fact.out
  rw [v.witness_mass, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  have h := (Nat.pow_dvd_pow_iff_le_right (k := 2) (l := 1) hp.one_lt).not.mpr (by decide)
  simpa only [pow_one] using h

theorem witness_multiple_balanced {D : Type} [DecidableEq D] (e : Y → D) (k : ℤ) :
    k • v.witness ∈ relations (fun j x => e (v.readout j x)) :=
  Submodule.smul_mem _ k (v.witness_balanced e)

theorem witness_multiple_mass (k : ℤ) :
    ∑ x, (k • v.witness) x * ((v.total x).val : ℤ) = k * (p : ℤ) := by
  rw [← v.witness_mass, Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

end OrderedPhases.Defect.Digits
