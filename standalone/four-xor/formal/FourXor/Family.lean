module

public import FourXor.Decay
public import FourXor.Size

@[expose] public section

noncomputable section

namespace FourXor

open FourGame FourAnalysis


/-- The finite game and its perfect strategy do not depend on the analytic
inverse bound. The latter is only used to estimate arbitrary classical tests. -/
theorem game_with_gap {n k : ℕ} {H : FourAlgebra.Mat n}
    {M : FourAlgebra.Operator n} (h : FourAlgebra.GoodPair H M k) :
    let G := FourAlgebra.Space n
    ∃ (D : Diagonal G) (s : G × G → ℂ),
      (∀ i j, i ≠ j → Function.Bijective (fun x => (D.questions i x, D.questions j x))) ∧
      PerfectFor (Bool × WeylBasis G) D.questions s ∧
      ∀ C : ℕ, 0 < C → Inverse G C → ∀ a b r t : G → ℂ,
        Bounded a → Bounded b → Bounded r → Bounded t →
        bias (D.questions 0) (D.questions 1) (D.questions 2) (D.questions 3) s a b r t ≤
          (2 : ℝ) ^ (-(k : ℝ) / (8 * (C : ℝ) ^ 2)) := by
  obtain ⟨hJ,hK,hS⟩ := initial_forms h
  let D := coordinatesOf h
  obtain ⟨B,P,hB,_,_,hp⟩ := D.choose_game hJ hK hS (fun _ _ => rfl)
  refine ⟨D,fun x => cis (P.target x),fun _ _ hij => D.independent hij,hp,?_⟩
  intro C hC inv a b r t ha hb hr ht
  exact payoff_decay P hB (cross_gap h) hC inv ha hb hr ht

/-- An explicit interface for every positive scale. The exponent constant C
in the last clause can be supplied uniformly for groups killed by 1024. -/
theorem four_players {k : ℕ} (hk : 0 < k) :
    let n := 1024*k
    let G := FourAlgebra.Space n
    Fintype.card G = 2 ^ (56*n) ∧
    (∀ x : G, 1024 • x = 0) ∧
    Fintype.card (Bool × WeylBasis G) = 2 ^ (28*n+1) ∧
    ∃ (L : Fin 4 → (G × G) →+ G) (s : G × G → ℂ),
      (∀ i j, i ≠ j → Function.Bijective (fun x => (L i x, L j x))) ∧
      PerfectFor (Bool × WeylBasis G) L s ∧
      ∀ C : ℕ, 0 < C → Inverse G C → ∀ a b r t : G → ℂ,
        Bounded a → Bounded b → Bounded r → Bounded t →
        bias (L 0) (L 1) (L 2) (L 3) s a b r t ≤
          (2 : ℝ) ^ (-(k : ℝ) / (8 * (C : ℝ) ^ 2)) := by
  obtain ⟨H,M,h⟩ := FourAlgebra.exists_pair hk
  obtain ⟨D,s,hpair,hp,hc⟩ := game_with_gap h
  exact ⟨question_size _, exponent_bound _, local_dimension _, D.questions,s,hpair,hp,hc⟩

end FourXor
