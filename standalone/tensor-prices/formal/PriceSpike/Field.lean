module

public import PriceSpike.Upper
public import PriceInfinite.Spike

/-! The upper bound in the alphabet convention of the profile theorem. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spike

open PhasePrices.Polar

variable {G A K : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup A]
  {p k a m : ℕ} [hp : Fact p.Prime] [Field K] [Fintype K] [CharP K p] [Module K G]

theorem degree_alphabet (ha : Fintype.card K = p^a) (hk : 0 < k)
    (f : (Fin m → G) → A) (hf : p^k • f = 0) :
    DegreeLT ((a * Module.finrank K G * m + k - 1)*(p-1)+1) f := by
  let _ := Module.compHom G (ZMod.castHom (dvd_refl p) K)
  refine degree_of_torsion ?_ hk f hf
  rw [Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K := K) (V := G),
    ha,pow_mul,pow_mul]

theorem degree_spike (ha : Fintype.card K = p^a) (hk : 0 < k) (b : Fin m → G)
    (t : A) (ht : addOrderOf t = p^k) :
    DegreeLT ((a * Module.finrank K G * m + k - 1)*(p-1)+1) (spike b t) := by
  apply degree_alphabet ha hk
  rw [spike_nsmul,← ht,addOrderOf_nsmul_eq_zero]
  classical
  funext x
  simp [spike]

end PhasePrices.Spike
