module

public import FourAnalysis.Closed
public import FourXor.Family

@[expose] public section

noncomputable section
namespace FourXor

open FourGame FourAnalysis FourAnalysis.Inversion

/-- Perfect finite-dimensional quantum play and exponential decay against
all bounded complex tests, with no inverse-theorem hypothesis. -/
theorem four_players_unconditional {k : ℕ} (hk : 0 < k) :
    let n := 1024*k
    let G := FourAlgebra.Space n
    Fintype.card G = 2 ^ (56*n) ∧
    (∀ x : G, 1024 • x = 0) ∧
    Fintype.card (Bool × WeylBasis G) = 2 ^ (28*n+1) ∧
    ∃ (L : Fin 4 → (G × G) →+ G) (s : G × G → ℂ),
      (∀ i j, i ≠ j → Function.Bijective (fun x => (L i x, L j x))) ∧
      PerfectFor (Bool × WeylBasis G) L s ∧
      ∀ a b r t : G → ℂ,
        Bounded a → Bounded b → Bounded r → Bounded t →
        bias (L 0) (L 1) (L 2) (L 3) s a b r t ≤
          (2 : ℝ) ^ (-(k : ℝ) / (8 * (genuineCost 1024 : ℝ) ^ 2)) := by
  obtain ⟨size, exp, dim, L, s, hp, hq, hc⟩ := four_players hk
  exact ⟨size, exp, dim, L, s, hp, hq,
    hc _ (genuineCost_pos _) (genuine_inverse (by decide) exp)⟩

end FourXor
