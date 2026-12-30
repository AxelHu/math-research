module

public import FourClasses.Decay
public import FourAnalysis.Closed

@[expose] public section

/-! # The rank bounds with no inverse hypothesis -/

noncomputable section
namespace FourClasses

open FourGame FourAnalysis FourAnalysis.Inversion FourLower

variable {G : Type*} [AddCommGroup G] [Fintype G] {D : Diagonal G} {A : Pairing G}
variable {s : G × G → Angle}

/-- The power is expressed in the actual image order, not a rounded binary rank. -/
theorem Represents.bounds (hs : Represents D A s) (hz : ∀ x, s x + s x = 0)
    {m : ℕ} (hm : 2 ≤ m) (he : ∀ x : G, m • x = 0) :
    (rho D A : ℝ) ^ (-(1:ℝ) / 4) / 8 ≤ signBias (AddMonoidHom.fst G G)
      (AddMonoidHom.snd G G) D.u D.v (phase ∘ s) ∧
    signBias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v (phase ∘ s) ≤
      complexBias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v (phase ∘ s) ∧
    complexBias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v (phase ∘ s) ≤
      (rho D A : ℝ) ^ (-(1:ℝ) / (16 * (genuineCost m : ℝ)^2)) := by
  rw [← value_eq hs.admissible]
  exact ⟨(hs.lower hz).2,sign_le_complex _ _ _ _ _,
    hs.decay (genuine_inverse hm he) (genuineCost_pos m)⟩

end FourClasses
end
