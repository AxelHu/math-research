module

public import FourDimension.Concrete

@[expose] public section

noncomputable section

namespace FourXor

open FourGame

open FourAnalysis FourClasses

/-- All estimates concern the same sign. In particular the lower bound
on the resources of every perfect tensor strategy applies to the targets
for which the classical upper bound is proved. -/
theorem all_properties {n k : ℕ} {H : FourAlgebra.Mat n} {M : FourAlgebra.Operator n}
    (h : FourAlgebra.GoodPair H M k) :
    let G := FourAlgebra.Space n
    ∃ (D : Diagonal G) (s : G × G → Angle),
      (∀ i j, i ≠ j → Function.Bijective (fun x => (D.questions i x, D.questions j x))) ∧
      PerfectFor (Bool × WeylBasis G) D.questions (fun x => cis (s x)) ∧
      SpectralBound D s (2^k) ∧
      (∃ J, Represents D J s ∧ (2^k)^2 ≤ rho D J) ∧
      ∀ C : ℕ, 0 < C → Inverse G C → ∀ a b r t : G → ℂ,
        Bounded a → Bounded b → Bounded r → Bounded t →
        bias (D.questions 0) (D.questions 1) (D.questions 2) (D.questions 3)
          (fun x => cis (s x)) a b r t ≤ (2 : ℝ) ^ (-(k : ℝ) / (8 * (C : ℝ) ^ 2)) := by
  obtain ⟨hJ,hK,hS⟩ := initial_forms h
  let D := coordinatesOf h
  obtain ⟨B,P,hB,_,_,hp⟩ := D.choose_game hJ hK hS (fun _ _ => rfl)
  have hBJ : Polarizes D (FourAlgebra.angle H) B := hB
  have hrep := phase_class hBJ P
  refine ⟨D, P.target, fun _ _ hij => D.independent hij, hp,
    spectral_bound hrep (cross_gap h),
    ⟨_, hrep, gap_class hrep.admissible (cross_gap h)⟩, ?_⟩
  intro C hC inv a b r t ha hb hr ht
  exact payoff_decay P hB (cross_gap h) hC inv ha hb hr ht

end FourXor
