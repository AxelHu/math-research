module
public import CommutingLifts.CollisionsRectRemove

/-!
# Interlacing expansion of an alternant at the last variable
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


def interlaces (a : Fin (n+1) → ℕ) := Fintype.piFinset (interval a)
def mass (a : Fin n → ℕ) := ∑ i, a i

variable (x : Fin (n+1) → R) (a : Fin (n+1) → ℕ) (v : Fin n → ℕ)

theorem between : v ∈ interlaces a ↔ ∀ i : Fin n, a i.succ ≤ v i ∧ v i ≤ a i.castSucc := by
  simp only [interlaces,Fintype.mem_piFinset,interval,mem_Icc]

theorem interlaces_shape (ha : Antitone a) (hv : v ∈ interlaces a) : Antitone v := by
  intro i j h
  rcases h.eq_or_lt with rfl|hlt
  · exact le_rfl
  have he : i.succ ≤ j.castSucc := hlt
  exact ((between a v).mp hv j).2.trans ((ha he).trans ((between a v).mp hv i).1)

theorem gap_sum (hv : v ∈ interlaces a) :
    (∑ i : Fin n, (a i.castSucc - v i)) + a (Fin.last n) = mass a - mass v := by
  have h (i : Fin n) (_ : i ∈ univ) := ((between a v).mp hv i).2
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_tsub_distrib _ h,mass,mass,Fin.sum_univ_castSucc a]
  omega

theorem expand_rows :
    (compressed x a).det =
      ∑ v ∈ interlaces a, x (Fin.last n) ^ (∑ i, (a i.castSucc - v i)) *
        (powers (x ∘ Fin.castSucc) v).det := by
  rw [compressed,row_sums]
  apply sum_congr rfl
  intro v _
  rw [← Finset.prod_pow_eq_pow_sum,← Matrix.det_mul_column]
  rfl

def gap (x : Fin (n+1) → R) := ∏ i : Fin n, (x i.castSucc - x (Fin.last n))

theorem power_branch (ha : Antitone a) :
    (powers x a).det = gap x * ∑ v ∈ interlaces a,
      (powers (x ∘ Fin.castSucc) v).det * x (Fin.last n) ^ (mass a - mass v) := by
  rw [remove x a ha,expand_rows,gap,mul_left_comm]
  apply congrArg
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [← gap_sum a v hv,pow_add]
  ac_rfl

theorem zero_branch :
    (powers x 0).det = gap x * (powers (x ∘ Fin.castSucc) 0).det := by
  have hz : interlaces (0 : Fin (n+1) → ℕ) = {0} := by
    ext v
    simp only [between,Pi.zero_apply,zero_le,true_and,nonpos_iff_eq_zero,
      mem_singleton,funext_iff]
  rw [power_branch x 0 (fun _ _ _ => le_rfl),hz,Finset.sum_singleton]
  simp [mass]

end Rect

end Collisions

end
end CommutingLifts
