module

public import FourDimension.Game
public import FourAnalysis.Closed

@[expose] public section

noncomputable section

namespace FourXor

open FourGame

open FourAnalysis FourClasses FourAnalysis.Inversion

/-- Main separation including a bound on every one-player reduced
eigenvalue of every perfect finite pure tensor realization. -/
theorem separation {k : ℕ} (hk : 0 < k) :
    let n := 1024*k
    let G := FourAlgebra.Space n
    Fintype.card G = 2 ^ (56*n) ∧
    (∀ x : G, 1024 • x = 0) ∧
    Fintype.card (Bool × WeylBasis G) = 2 ^ (28*n+1) ∧
    ∃ (D : Diagonal G) (s : G × G → Angle),
      (∀ i j, i ≠ j → Function.Bijective (fun x => (D.questions i x, D.questions j x))) ∧
      PerfectFor (Bool × WeylBasis G) D.questions (fun x => cis (s x)) ∧
      SpectralBound D s (2^k) ∧
      (∃ J, Represents D J s ∧ (2^k)^2 ≤ rho D J) ∧
      ∀ a b r t : G → ℂ,
        Bounded a → Bounded b → Bounded r → Bounded t →
        bias (D.questions 0) (D.questions 1) (D.questions 2) (D.questions 3)
          (fun x => cis (s x)) a b r t ≤
          (2 : ℝ) ^ (-(k : ℝ) / (8 * (genuineCost 1024 : ℝ) ^ 2)) := by
  obtain ⟨H, M, h⟩ := FourAlgebra.exists_pair hk
  obtain ⟨D, s, hp, hq, he, hr, hc⟩ := all_properties h
  exact ⟨question_size _, exponent_bound _, local_dimension _, D, s, hp, hq, he, hr,
    hc _ (genuineCost_pos 1024)
      (genuine_inverse (m := 1024) (by decide) (exponent_bound _))⟩

end FourXor
