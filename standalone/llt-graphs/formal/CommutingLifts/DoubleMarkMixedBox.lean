module
public import CommutingLifts.DoubleMarkEuler

/-!
# The overlap of the canonical matrix with the four pieces of the minor module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace MixedBox
variable {R I J : Type*} [CommRing R]

structure Block (R I J : Type*) [CommRing R] where
  d : I → J → R
  c : R
  x : J → R
  y : I → R
  across : ∀ i j l, d i j * x l = d i l * x j
  along : ∀ i j k, d i j * y k = d k j * y i

namespace Block
variable (P : Block R I J)

def minor (i : I) (j : J) : R := P.c * P.d i j - P.y i * P.x j

def divisors : Ideal R :=
  Ideal.span (Set.range (fun t : I × J => P.minor t.1 t.2))

def rows := Submodule.span R (Set.range P.minor)

def columns := Submodule.span R (Set.range (fun j i => P.minor i j))

def box : Ideal R where
  carrier := {q | q * P.c ∈ P.divisors ∧ q • P.x ∈ P.rows ∧ q • P.y ∈ P.columns ∧
    ∃ a : R, ∀ i j, q * P.d i j = a * P.minor i j}
  zero_mem' := by
    refine ⟨by simp, by simp, by simp, 0, ?_⟩
    simp
  add_mem' := by
    rintro q r ⟨hq,hx,hy,a,ha⟩ ⟨hr,hx',hy',b,hb⟩
    refine ⟨?_, ?_, ?_, a+b, ?_⟩
    · rw [add_mul]
      exact P.divisors.add_mem hq hr
    · rw [add_smul]
      exact P.rows.add_mem hx hx'
    · rw [add_smul]
      exact P.columns.add_mem hy hy'
    · intro i j
      rw [add_mul, ha, hb, add_mul]
  smul_mem' := by
    rintro t q ⟨hq,hx,hy,a,ha⟩
    refine ⟨?_, ?_, ?_, t*a, ?_⟩
    · rw [smul_eq_mul, mul_assoc]
      exact P.divisors.mul_mem_left _ hq
    · rw [smul_eq_mul, mul_smul]
      exact P.rows.smul_mem t hx
    · rw [smul_eq_mul, mul_smul]
      exact P.columns.smul_mem t hy
    · intro i j
      rw [smul_eq_mul, mul_assoc, ha, mul_assoc]

theorem exchange (i : I) (j : J) (k : I) (l : J) :
    P.minor i j * P.d k l = P.d i j * P.minor k l := by
  unfold minor
  linear_combination P.x j * P.along i l k + P.y k * P.across i j l

theorem contains : P.divisors ≤ P.box := by
  rw [divisors, Ideal.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine ⟨?_, ?_, ?_, P.d i j, P.exchange i j⟩
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(i,j),rfl⟩)
  · have hx : P.minor i j • P.x = P.x j • P.minor i := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, minor]
      linear_combination P.c * P.across i j l
    rw [hx]
    exact P.rows.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  · have hy : P.minor i j • P.y = P.y i • (fun k => P.minor k j) := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, minor]
      linear_combination P.c * P.along i j k
    rw [hy]
    exact P.columns.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)

def inside (K : Type*) : Submodule R (K → R) where
  carrier := {v | ∀ i, v i ∈ P.divisors}
  zero_mem' := fun _ => P.divisors.zero_mem
  add_mem' := fun hx hy i => P.divisors.add_mem (hx i) (hy i)
  smul_mem' := fun r _ hx i => P.divisors.mul_mem_left r (hx i)

theorem rows_inside : P.rows ≤ P.inside J := by
  rw [rows, Submodule.span_le]
  rintro _ ⟨i,rfl⟩ j
  exact Ideal.subset_span ⟨(i,j),rfl⟩

theorem columns_inside : P.columns ≤ P.inside I := by
  rw [columns, Submodule.span_le]
  rintro _ ⟨j,rfl⟩ i
  exact Ideal.subset_span ⟨(i,j),rfl⟩

/-- The only condition for the reverse inclusion is faithfulness of the entries
after passing to the quotient by the minors. -/
theorem equality
    (hf : ∀ q, q * P.c ∈ P.divisors → (∀ j, q * P.x j ∈ P.divisors) →
      (∀ i, q * P.y i ∈ P.divisors) → (∀ i j, q * P.d i j ∈ P.divisors) →
      q ∈ P.divisors) : P.box = P.divisors := by
  refine le_antisymm ?_ P.contains
  rintro q ⟨hc,hx,hy,a,ha⟩
  refine hf _ hc (P.rows_inside hx) (P.columns_inside hy) ?_
  intro i j
  rw [ha]
  exact P.divisors.mul_mem_left _ (Ideal.subset_span ⟨(i,j),rfl⟩)

end Block
end MixedBox

end DoubleMark

end
end CommutingLifts
