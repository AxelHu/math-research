import SmallCharacteristic.Recurrence

/-!
The inverse matrix in Lemma 4.1. Multiplying the inverse by det(M)^s
keeps all computations in the polynomial ring and preserves Hasse gaps.
-/

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] {s l : ℕ}

noncomputable def numerator (M : Mat K) (s : ℕ) : Mat K :=
  M.det ^ (s - 1) • M.adjugate

theorem numerator_mul (M : Mat K) (hs : 0 < s) :
    numerator M s * M = M.det ^ s • (1 : Mat K) := by
  rw [numerator, smul_mul_assoc, adjugate_mul, smul_smul,
    ← pow_succ, Nat.sub_add_cancel hs]

theorem jet_product (N M : Mat K) (n : ℕ) :
    jet (N * M) n =
      ∑ k ∈ Finset.range (n + 1), jet N k * jet M (n - k) := by
  apply Matrix.ext
  intro i j
  simp only [jet, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply,
    Fin.sum_univ_two, map_add, hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_add_distrib]

theorem jet_step {M N : Mat K} {n : ℕ}
    (hrec : ∀ j, j ≤ n → M.det • jet M (j + 1) = jet M j * M.adjugate * jet M 1)
    (hlo : jet (N * M) n = 0) (hhi : jet (N * M) (n + 1) = 0)
    (hd : M.det ≠ 0) : jet N (n + 1) = 0 := by
  rw [jet_product] at hlo
  rw [jet_product, Finset.sum_range_succ, Nat.sub_self, jet_zero] at hhi
  have hsum :
      M.det • (∑ k ∈ Finset.range (n + 1), jet N k * jet M (n + 1 - k)) =
        (∑ k ∈ Finset.range (n + 1), jet N k * jet M (n - k)) *
          M.adjugate * jet M 1 := by
    rw [Finset.smul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    rw [show n + 1 - k = n - k + 1 by omega, ← mul_smul_comm, hrec _ (by omega),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [hlo, zero_mul, zero_mul] at hsum
  have cancel {A : Mat K} (h : M.det • A = 0) : A = 0 := by
    apply Matrix.ext
    intro i j
    have hentry : M.det * A i j = 0 := congrArg (fun B => B i j) h
    exact (mul_eq_zero.mp hentry).resolve_left hd
  rw [cancel hsum, zero_add] at hhi
  apply cancel
  have hz := congrArg (fun A => A * M.adjugate) hhi
  dsimp only at hz
  rw [Matrix.mul_assoc, mul_adjugate, mul_smul_comm, mul_one, zero_mul] at hz
  exact hz

variable [Infinite K] {p a : ℕ}

theorem numerator_product_zero [ExpChar K p] (hs : s = p ^ a)
    (M : Mat K) {j : ℕ} (h1 : 0 < j) (hj : j < s) :
    jet (numerator M s * M) j = 0 := by
  rw [numerator_mul M (by omega)]
  apply Matrix.ext
  intro i k
  rw [jet, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.zero_apply]
  split
  · rw [mul_one, Sparse.power_zero hs _ h1 hj]
  · rw [mul_zero, map_zero]

/-- The full polynomial form of the inverse-matrix Hasse conclusion. -/
theorem numerator_gap [ExpChar K p] (hs : s = p ^ a)
    {M : Mat K} {v : Vec K} (hd : M.det ≠ 0)
    (hcop : IsCoprime (v 0) (v 1))
    (hdeg : l + l + l < max (v 0).natDegree (v 1).natDegree)
    (hb : Bounded M l)
    (hv : ∀ i j, 2 ≤ j → j < s → hasseDeriv j (v i) = 0)
    (hprod : ∀ i j, 1 ≤ j → j < s → hasseDeriv j ((M *ᵥ v) i) = 0)
    {n : ℕ} (h2 : 2 ≤ n) (hn : n < s) :
    jet (numerator M s) n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    exact jet_step
      (fun _ hj => recurrence hcop hdeg hb hv hprod (by omega))
      (numerator_product_zero hs M (by omega) (by omega))
      (numerator_product_zero hs M (by omega) hn) hd

end SmallCharacteristic.Inverse
