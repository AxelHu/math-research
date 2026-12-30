module

public import FourXor.Source

@[expose] public section

noncomputable section

namespace FourXor

open FourGame FourAnalysis


open FourAlgebra

theorem question_size (n : ℕ) : Fintype.card (FourAlgebra.Space n) = 2 ^ (56*n) := by
  unfold FourAlgebra.Space Site Side
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, ← pow_add]
  change 2 ^ (4*n*2 + 6*n*2 + 8*n*2 + 10*n*2) = _
  congr 1
  ring

theorem local_dimension (n : ℕ) :
    Fintype.card (Bool × WeylBasis (FourAlgebra.Space n)) = 2 ^ (28*n+1) := by
  have he : Nat.card (FourAlgebra.Space n) = (2 ^ (28*n)) ^ 2 := by
    rw [Nat.card_eq_fintype_card, question_size, ← pow_mul]
    congr 1
    ring
  simp only [Fintype.card_prod, Fintype.card_bool, WeylBasis, Fintype.card_fin, he,
    Nat.sqrt_eq']
  rw [pow_succ, mul_comm]

theorem exponent_bound (n : ℕ) (x : FourAlgebra.Space n) : 1024 • x = 0 := by
  funext i a r
  change 1024 • (x i a r) = 0
  have hd : 2 ^ height i ∣ (1024 : ℕ) :=
    Nat.pow_dvd_pow 2 (show height i ≤ 10 from by unfold height; omega)
  obtain ⟨m,hm⟩ := hd
  rw [nsmul_eq_mul, hm, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

end FourXor
