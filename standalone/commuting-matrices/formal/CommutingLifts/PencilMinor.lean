module
public import CommutingLifts.PencilDegree

/-!
# The polynomial degree test for large minors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Vectorized columns sampled at a common list of entry positions. -/
def columns {S : Type*} (u v : κ → ι) (W : κ → Matrix ι ι S) : Matrix κ κ S :=
  Matrix.of fun i j => W j (u i) (v i)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem columns_apply {S : Type*} (u v : κ → ι) (W : κ → Matrix ι ι S) (i j : κ) :
    columns u v W i j = W j (u i) (v i) := rfl

private theorem degree_gap {n m : ℕ} (hn : 0 < n) (hm : n < m) :
    m * (n - 1) < (m - 1) * n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hm).ne'
  simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
  omega

/-- If a minor of the numerators has the predicted divisor, its original
minor is zero above size n. No reducedness or characteristic assumption. -/
theorem minor_zero_of_pencil (A : Matrix ι ι R) (u v : κ → ι) (W : κ → Matrix ι ι R)
    (hm : Fintype.card ι < Fintype.card κ)
    (hd : A.charpoly ^ (Fintype.card κ - 1) ∣ (columns u v (numerator A ∘ W)).det) :
    (columns u v W).det = 0 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hm)
  have hn := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨u j⟩)
  let T := columns u v (numerator A ∘ W)
  let d := Fintype.card ι - 1
  have ht (i j : κ) : (T i j).natDegree ≤ d := numerator_degree A (W j) (u i) (v i)
  have hz : T.det = 0 := by
    by_contra h
    have hb := ((A.charpoly_monic.pow _).natDegree_le_of_dvd h hd).trans (det_degree T d ht)
    rw [A.charpoly_monic.natDegree_pow, charpoly_natDegree_eq_dim] at hb
    exact (degree_gap hn hm).not_ge hb
  have he : T.map (fun p => p.coeff d) = columns u v W := by
    ext i j
    exact numerator_head A (W j) (u i) (v i)
  rw [← he, ← det_head T d ht, hz, coeff_zero]

end Plane

end
end CommutingLifts
