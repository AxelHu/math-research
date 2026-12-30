module

public import FourClasses.Corrected

@[expose] public section

/-! # Unrestricted correlation from genuine quadratic inversion -/

noncomputable section
namespace FourClasses

open FourGame FourAnalysis FourLower

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {A : Pairing G}
variable {s : G × G → Angle}

theorem value_eq [Finite G] (ha : Admissible D A) :
    value (rho D A) = (rho D A : ℝ) ^ (-(1:ℝ)/4) := by
  obtain ⟨P,Q,_,_,he⟩ := rho_cross_spec ha
  rw [← he,value_sq,Nat.cast_pow,Real.sqrt_eq_rpow,Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity),← Real.rpow_natCast_mul (by positivity)]
  norm_num

theorem Represents.decay [Fintype G] (hs : Represents D A s) {C : ℕ}
    (inv : Inverse G C) (hc : 0 < C) :
    complexBias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v (phase ∘ s)
      ≤ (rho D A : ℝ) ^ (-(1:ℝ) / (16 * (C : ℝ)^2)) := by
  obtain ⟨B,q,hB,hq,hl⟩ := hs
  rw [← hl.equivalence.invariant]
  apply complex_le
  intro a b r t ha hb hr ht
  have hpair (i j : Fin 4) (hij : i ≠ j) : Coordinates (D.questions i) (D.questions j) :=
    D.independent hij
  obtain ⟨p,u,hp,hu,he⟩ := replace_two inv (hpair 0 1 (by decide))
    (hpair 0 2 (by decide)) (hpair 0 3 (by decide)) (hpair 1 2 (by decide))
    (hpair 1 3 (by decide)) (refinement_quadratic hq) ha hb hr ht
  have h := he.trans (exact_upper hB hq hp hu hr ht)
  rw [value_eq hB.admissible] at h
  apply le_of_pow_le_pow_left₀ (by positivity : (2*C)^2 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [show -(1:ℝ) / (16 * (C : ℝ)^2) * (2 * (C : ℝ))^2 = -1/4 by
    have hC : (C : ℝ) ≠ 0 := by positivity
    field_simp
    ring]
  exact h

end FourClasses
end
