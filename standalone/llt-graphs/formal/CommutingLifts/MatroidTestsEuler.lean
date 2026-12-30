module
public import CommutingLifts.MatroidTestsTop
public import CommutingLifts.CumulantsSeries

/-!
# The Euler expression in the original graded tableau inventory
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate Chains Matrix Degree

namespace Flats

variable {s d : ℕ} {K I : Type*} [Field K] [LinearOrder I] [Fintype I]
    {P Q : Type*} [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q] [OrderTop Q]
    (S : Slice K s d) (A : System K s I)
    (F : Flats s d P) (G : Flats s d Q)

variable (w : Part s → I → ℕ) (j : ℕ)

variable [Fintype P]

/-- Signed sum over flat chains. In an incidence algebra this is the
Möbius transform to the top. The chain form specifies all signs directly. -/
def mobius {R : Type*} [AddCommGroup R] (f : Part s → R) : R :=
  ∑ i ∈ range (d+1), (-1 : ℤ)^i •
    ∑ l : Cell P (i+1), f (F.label (l.val.headD ⊤))

theorem map_mobius {R T : Type*} [AddCommGroup R] [AddCommGroup T]
    (g : R →+ T) (f : Part s → R) :
    g (F.mobius f) = F.mobius (fun a => g (f a)) := by
  unfold mobius
  simp only [map_sum, map_zsmul]

theorem mobius_sum {R J : Type*} [AddCommGroup R] (t : Finset J) (f : J → Part s → R) :
    F.mobius (fun a => ∑ i ∈ t, f i a) = ∑ i ∈ t, F.mobius (f i) := by
  unfold mobius
  rw [sum_comm (s := t)]
  apply sum_congr rfl
  intro i _
  rw [← Finset.smul_sum, sum_comm (s := t)]

def value {d : ℕ} (a : Part s) : ℤ := ∑ i, Series.count d (w a i) j

def coefficient : ℤ :=
  (-1 : ℤ)^d * F.mobius (value (d := d) w j)

omit [LinearOrder I] in
theorem rank_term (K : Type*) [Field K] (n : ℕ) :
    (finrank K (F.Term w j K n) : ℤ) =
      ∑ l : Cell P n, value (d := d) w j (F.label (l.val.headD ⊤)) := by
  rw [Module.finrank_pi]
  simp only [Token, Fintype.card_sigma, Nat.cast_sum, value, Series.count, Series.Terms]

theorem rank_top (hw : A.Graded w) :
    (finrank K (F.Top S A w j) : ℤ) = F.coefficient w j := by
  have hb := (F.summand S A w j hw).inherit_exactness (F.below S A)
  have he := (F.finiteComplex S A w j hw).frontier hb d le_rfl
  change _ = -((-1 : ℤ)^d * finrank K (LinearMap.range (F.diff S A w j d))) at he
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (F.diff S A w j d))
  change finrank K (F.Top S A w j) + _ = _ at hq
  rw [coefficient, mobius]
  simp_rw [← F.rank_term w j K, zsmul_eq_mul, Int.cast_id]
  rw [Finset.sum_range_succ, he, ← hq, Nat.cast_add, ← mul_neg,
    ← mul_add, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  abel

end Flats

end MatroidTests

end
end CommutingLifts
