module

public import FourDimension.Weight
public import FourXor.Family

@[expose] public section

noncomputable section

namespace FourXor

open FourGame

open FourReverse FourClasses FourSupport FourAnalysis FourDimension

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {s : G × G → Angle}
  {J : Pairing G} {B : I → Pairing G} {k : ℕ}

theorem phase_class (hB : Polarizes D J B) (P : (D.table B).Phases) :
    Represents D J P.target := by
  refine ⟨B, P.q, hB, P.law, P.a, ?_⟩
  intro x
  rw [Pi.sub_apply, Table.Phases.target, Table.corrected, add_sub_cancel_left, Fin.sum_univ_four]
  rfl

theorem gap_class [Finite G] (ha : Admissible D J)
    (h : Gap D J (J.comp D.M.toAddMonoidHom) k) : (2^k)^2 ≤ rho D J := by
  obtain ⟨P,Q,hp,hq,hρ⟩ := rho_cross_spec ha
  obtain ⟨L,hl,hn⟩ := h P Q hp hq
  rw [← hρ]
  apply Nat.pow_le_pow_left
  apply le_trans hn
  have hm : L = -cross D P Q := by
    ext x y
    rw [← hl, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, cross_apply, neg_sub]
  have he : size L ≤ size (cross D P Q) := by
    apply size_le id
    intro x y e
    rw [hm, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, show cross D P Q x = _ from e]
    rfl
  exact he

/-- The same statement applies to every possible common finite basis,
including registers padded by unused dimensions. -/
def SpectralBound (D : Diagonal G) (s : G × G → Angle) (d : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X]
    (A : I → G → Operator X) (ψ : Space (I → X)),
    (∀ j x, (A j x).IsSymmetric ∧ Function.Involutive (A j x)) →
    ‖ψ‖ = 1 → Wins D s A ψ → ∀ (i : I) (r : ℝ),
      Module.End.HasEigenvalue (reduced i ψ) (r : ℂ) → r ≤ 1 / (d : ℝ)

theorem spectral_bound [Finite G] (hr : Represents D J s)
    (h : Gap D J (J.comp D.M.toAddMonoidHom) k) :
    SpectralBound D s (2^k) := by
  intro X _ _ A ψ hA hn hw i r he
  exact eigenvalue_bound hr hA hn hw i he (by positivity)
    ((gap_class hr.admissible h).trans (rho_le_least hr.admissible))

end FourXor
