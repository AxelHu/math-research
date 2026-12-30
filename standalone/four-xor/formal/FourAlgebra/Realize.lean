module

public import FourAlgebra.Lift

@[expose] public section

/-!
# Descent of compatible lifts and construction of the fixed operator
-/

namespace FourAlgebra

open Matrix

variable {n : ℕ}

def rep (x : Space n) : Raw n := fun i a r => (x i a r).cast

theorem reduce_rep (x : Space n) : reduce (rep x) = x := by
  funext i a r
  exact ZMod.intCast_zmod_cast (x i a r)

theorem rep_diff {x y : Raw n} (h : reduce x = reduce y)
    (i : Site) (a : Side) (r : Fin n) : (2 : ℤ)^height i ∣ x i a r - y i a r := by
  have he := congrFun (congrFun (congrFun h.symm i) a) r
  simp only [reduce, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_pow] at he
  exact he

variable {T : System n}

theorem Compatible.entry (hT : Compatible T) (i j : Site)
    (a b : Side) (r s : Fin n) : (2 : ℤ)^height i ∣ T i j a b r s * 2^height j := by
  rcases lt_or_ge j i with h | h
  · obtain ⟨X, he⟩ := hT i j h
    have hv : j.val < i.val := h
    have hm : height j ≤ height i := by unfold height; omega
    rw [he, Matrix.smul_apply, Matrix.smul_apply]
    change (2 : ℤ)^height i ∣ 2^(height i - height j) * X a b r s * 2^height j
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hm]
    exact dvd_mul_right _ _
  · have hv : i.val ≤ j.val := h
    have hm : height i ≤ height j := by unfold height; omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _

theorem Compatible.descend (hT : Compatible T) {x y : Raw n} (h : reduce x = reduce y) :
    reduce (eval T x) = reduce (eval T y) := by
  funext i a r
  simp only [reduce, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_pow,
    eval, Finset.sum_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun s _ => ?_
  rw [← mul_sub]
  exact (hT.entry i j a b r s).trans (mul_dvd_mul_left _ (rep_diff h.symm j b s))

theorem Compatible.realize (hT : Compatible T) :
    ∃ f : Operator n, Represents T f := by
  let f : Operator n :=
    { toFun := fun y => reduce (eval T (rep y))
      map_zero' := by
        have hs : rep (0 : Space n) = 0 := by
          funext i a r
          simp [rep]
        rw [hs]
        funext i a r
        simp [reduce, eval]
      map_add' := by
        intro x y
        have he : reduce (rep (x+y)) = reduce (rep x + rep y) := by
          rw [reduce_rep]
          funext i a r
          simp [reduce, rep]
        rw [hT.descend he]
        funext i a r
        simp only [reduce, eval, Pi.add_apply, Matrix.mulVec_add,
          Finset.sum_add_distrib, Int.cast_add] }
  refine ⟨f, fun x => hT.descend ?_⟩
  rw [reduce_rep]

theorem Shape.compatible {U : Site → Site → Mat n} (hm : Shape U T) :
    Compatible T := fun i j hij => (hm.lower i j hij).weaken (Nat.le_add_right _ _)

/-- The reverse blocks use a lift of the adjoint on the internal factor.
No property of the reverse transport beyond its depth is needed by the
leading-term argument. -/
def model (U V : Site → Site → Mat n) : System n :=
  Matrix.of fun i j =>
    if i = j then rot n
    else if i < j then ((2 : ℤ) ^ depth i j) • twice (U i j)
    else ((2 : ℤ) ^ (height i - height j + depth j i)) • twice (V j i)

theorem model_shape (U V : Site → Site → Mat n) : Shape U (model U V) where
  lower i j hij := by
    refine ⟨twice (V j i), ?_⟩
    simp [model, ne_of_gt hij, not_lt_of_ge hij.le]
  diag i := by simp [model]
  upper i j hij := by simp [model, ne_of_lt hij, hij]

def liftBin (A : Bin n) : Mat n := Matrix.of fun i j => (A i j).cast

theorem binary_liftBin (A : Bin n) : binary (liftBin A) = A := by
  ext i j
  exact ZMod.intCast_zmod_cast (A i j)

/-- Encoding of the three random matrices on the edges among sites 1,2,3. -/
def encode (A B C : Bin n) (i j : Site) : Mat n :=
  if i = 1 ∧ j = 2 then liftBin A else
  if i = 1 ∧ j = 3 then liftBin B else
  if i = 2 ∧ j = 3 then liftBin C else 1

end FourAlgebra
