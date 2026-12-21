import SmallCharacteristic.Sparse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

abbrev Mat (K : Type*) [Field K] := Matrix (Fin 2) (Fin 2) K[X]
abbrev Vec (K : Type*) [Field K] := Fin 2 → K[X]

variable {K : Type*} [Field K] {s l : ℕ}

noncomputable def jet (M : Mat K) (j : ℕ) : Mat K := M.map (hasseDeriv j)

def Bounded (M : Mat K) (l : ℕ) : Prop := ∀ i j, (M i j).natDegree ≤ l

theorem short_relation {A B U V : K[X]} (hcop : IsCoprime A B)
    (hu : U.natDegree < max A.natDegree B.natDegree)
    (hv : V.natDegree < max A.natDegree B.natDegree)
    (he : U * A + V * B = 0) :
    U = 0 ∧ V = 0 := by
  rcases le_total B.natDegree A.natDegree with h | h
  · rw [max_eq_left h] at hu hv
    have hd : A ∣ V * B := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact dvd_neg.mpr (dvd_mul_left A U)
    have hz := eq_zero_of_dvd_of_natDegree_lt (hcop.dvd_of_dvd_mul_right hd) hv
    rw [hz, zero_mul, add_zero] at he
    exact ⟨(mul_eq_zero.mp he).resolve_right
      (fun e => by rw [e, natDegree_zero] at hu; omega), hz⟩
  · rw [max_eq_right h] at hu hv
    have hd : B ∣ U * A := by
      rw [eq_neg_of_add_eq_zero_left he]
      exact dvd_neg.mpr (dvd_mul_left B V)
    have hz := eq_zero_of_dvd_of_natDegree_lt (hcop.symm.dvd_of_dvd_mul_right hd) hu
    rw [hz, zero_mul, zero_add] at he
    exact ⟨hz, (mul_eq_zero.mp he).resolve_right
      (fun e => by rw [e, natDegree_zero] at hv; omega)⟩

theorem short_matrix {M : Mat K} {v : Vec K}
    (hcop : IsCoprime (v 0) (v 1))
    (hdeg : l < max (v 0).natDegree (v 1).natDegree)
    (hb : Bounded M l) (he : M *ᵥ v = 0) : M = 0 := by
  apply Matrix.ext
  intro i j
  have hrow : M i 0 * v 0 + M i 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun he i
  have h := short_relation hcop ((hb i 0).trans_lt hdeg)
    ((hb i 1).trans_lt hdeg) hrow
  fin_cases j
  · exact h.1
  · exact h.2

theorem jet_bound {M : Mat K} (hb : Bounded M l) (n : ℕ) :
    Bounded (jet M n) l := by
  intro i j
  exact (natDegree_hasseDeriv_le (M i j) n).trans
    ((Nat.sub_le _ _).trans (hb i j))

theorem product_bound {M N : Mat K} {m : ℕ} (hb : Bounded M l) (hc : Bounded N m) :
    Bounded (M * N) (l + m) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact (natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add (hb i 0) (hc 0 j)))
      (natDegree_mul_le.trans (Nat.add_le_add (hb i 1) (hc 1 j))))

theorem adjugate_bound {M : Mat K} (hb : Bounded M l) :
    Bounded M.adjugate l := by
  intro i j
  rw [adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> exact hb _ _

theorem determinant_bound {M : Mat K} (hb : Bounded M l) :
    M.det.natDegree ≤ l + l := by
  rw [det_fin_two]
  exact (natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add (hb 0 0) (hb 1 1)))
      (natDegree_mul_le.trans (Nat.add_le_add (hb 0 1) (hb 1 0))))

theorem leibniz_two (F G : K[X]) (n : ℕ)
    (hg : ∀ j, 2 ≤ j → j ≤ n + 1 → hasseDeriv j G = 0) :
    hasseDeriv (n + 1) (F * G) =
      hasseDeriv (n + 1) F * G + hasseDeriv n F * hasseDeriv 1 G := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range n, hasseDeriv k F * hasseDeriv (n + 1 - k) G = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    rw [hg _ (by omega) (by omega), mul_zero]
  simp only [hzero, zero_add, Nat.sub_self, Nat.add_sub_cancel_left,
    hasseDeriv_zero']
  exact add_comm _ _

theorem matrix_leibniz (M : Mat K) (v : Vec K) (n : ℕ)
    (hv : ∀ i j, 2 ≤ j → j ≤ n + 1 → hasseDeriv j (v i) = 0)
    (hprod : ∀ i, hasseDeriv (n + 1) ((M *ᵥ v) i) = 0) :
    jet M (n + 1) *ᵥ v + jet M n *ᵥ (fun i => hasseDeriv 1 (v i)) = 0 := by
  funext i
  have h := hprod i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add,
    leibniz_two _ _ n (hv _)] at h
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, jet, Matrix.map_apply]
  rw [add_add_add_comm]
  exact h

theorem jet_zero (M : Mat K) : jet M 0 = M := by
  apply Matrix.ext
  intro i j
  exact hasseDeriv_zero' _

/-- Up to multiplication by the determinant, successive Hasse derivatives
satisfy a single first-order recurrence. -/
theorem recurrence {M : Mat K} {v : Vec K}
    (hcop : IsCoprime (v 0) (v 1))
    (hdeg : l + l + l < max (v 0).natDegree (v 1).natDegree)
    (hb : Bounded M l)
    (hv : ∀ i j, 2 ≤ j → j < s → hasseDeriv j (v i) = 0)
    (hprod : ∀ i j, 1 ≤ j → j < s → hasseDeriv j ((M *ᵥ v) i) = 0)
    {n : ℕ} (hn : n + 1 < s) :
    M.det • jet M (n + 1) = jet M n * M.adjugate * jet M 1 := by
  let u : Vec K := fun i => hasseDeriv 1 (v i)
  have hfirst : jet M 1 *ᵥ v + M *ᵥ u = 0 := by
    have h := matrix_leibniz M v 0 (fun _ _ he hl => by omega)
      (fun i => hprod i _ (by omega) (by omega))
    rw [jet_zero] at h
    exact h
  have hnext : jet M (n + 1) *ᵥ v + jet M n *ᵥ u = 0 :=
    matrix_leibniz M v n (fun i j h hj => hv i j h (by omega))
      (fun i => hprod i _ (by omega) hn)
  have hsolve : M.adjugate *ᵥ jet M 1 *ᵥ v = -(M.det • u) := by
    rw [eq_neg_of_add_eq_zero_left hfirst, mulVec_neg, mulVec_mulVec,
      adjugate_mul, smul_mulVec, one_mulVec]
  apply sub_eq_zero.mp
  apply short_matrix hcop hdeg
  · intro i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans
        (Nat.add_le_add (determinant_bound hb) (jet_bound hb _ i j)))
        (product_bound (product_bound (jet_bound hb n) (adjugate_bound hb))
          (jet_bound hb 1) i j))
  · rw [sub_mulVec, smul_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      hsolve, mulVec_neg, mulVec_smul, sub_neg_eq_add, ← smul_add, hnext, smul_zero]

end SmallCharacteristic.Inverse
