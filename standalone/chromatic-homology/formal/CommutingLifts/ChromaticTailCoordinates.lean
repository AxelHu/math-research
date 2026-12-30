module
public import CommutingLifts.ChromaticTailDiagonal

/-!
# Coefficient coordinates and the principal relation after changing the endpoint length
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

open Polynomial

variable {R : Type*} [CommRing R] {x : R} {m t : ℕ}

/-- After truncating the other variable at t ≤ m, every multiple of
the edge relation is still a scalar multiple from the base ring. -/
lemma relation_dvd_iff (hx : x^m = 0) (ht : t ≤ m) (p : Trunc R t) :
    relation x m t ∣ p ↔ ∃ a : R, p = a • relation x m t := by
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective b
    refine ⟨f.eval x, ?_⟩
    rw [Algebra.smul_def, mul_comm _ (relation x m t), ← sub_eq_zero, ← mul_sub]
    have hd : difference x t ∣ AdjoinRoot.mk (X^t) f - algebraMap R _ (f.eval x) := by
      rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_sub, difference]
      exact map_dvd _ X_sub_C_dvd_sub_C_eval
    obtain ⟨w, hw⟩ := hd
    rw [hw, ← mul_assoc, mul_comm (relation x m t), difference_mul_relation hx ht, zero_mul]
  · rintro ⟨a, rfl⟩
    rw [Algebra.smul_def]
    exact dvd_mul_left _ _

lemma diagonal_coeff (x : R) {i : ℕ} (hi : i < m) :
    (diagonal x m).coeff i = x^(m-1-i) := by
  simp only [diagonal, finsetSum_coeff, ← map_pow, coeff_mul_C, coeff_X_pow,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, ite_eq_left hi]

variable [Nontrivial R]

def coords (R : Type*) [CommRing R] [Nontrivial R] (t : ℕ) :
    Trunc R t ≃ₗ[R] (Fin t → R) :=
  (AdjoinRoot.powerBasisAux' (monic_X_pow (R := R) t)).equivFun.trans
    (LinearEquiv.piCongrLeft R (fun _ : Fin t => R) (finCongr (natDegree_X_pow t)))

lemma coords_mk (p : R[X]) (i : Fin t) :
    coords R t (AdjoinRoot.mk (X^t) p) i = p.coeff i := by
  change (AdjoinRoot.powerBasisAux' (monic_X_pow (R := R) t)).equivFun
    (AdjoinRoot.mk _ p) (Fin.cast (natDegree_X_pow t).symm i) = _
  rw [Module.Basis.equivFun_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk, modByMonic_eq_sub_mul_div, coeff_sub]
  have hz := X_pow_dvd_iff.mp
    (dvd_mul_right ((X : R[X])^t) (p /ₘ X^t)) i i.isLt
  exact (congrArg (fun z => p.coeff i - z) hz).trans (sub_zero _)

lemma coords_relation (x : R) (ht : t ≤ m) (i : Fin t) :
    coords R t (relation x m t) i = x^(m-1-i.val) := by
  rw [relation, coords_mk, diagonal_coeff x (i.isLt.trans_le ht)]

lemma coords_relation_last (x : R) {n : ℕ} (hn : n+1 ≤ m) :
    coords R (n+1) (relation x m (n+1)) (Fin.last n) = x^(m-(n+1)) := by
  rw [coords_relation x hn, Fin.val_last, Nat.sub_sub, add_comm 1]

lemma coords_relation_lower (x : R) {n : ℕ} (hn : n+1 ≤ m) (i : Fin n) :
    coords R (n+1) (relation x m (n+1)) i.castSucc =
      x^(m-(n+1)) * x^(n-i.val) := by
  rw [coords_relation x hn, ← pow_add, Fin.val_castSucc]
  congr 1
  omega

end ChromaticTail

end
end CommutingLifts
