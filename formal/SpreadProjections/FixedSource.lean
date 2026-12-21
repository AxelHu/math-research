import SpreadProjections.Delta

/-! Independent source and angle, conditioned in the reverse direction. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


namespace Law

variable {X Θ H : Type*} [Fintype X] [Fintype Θ] (ρ : Law X) (κ : Law Θ)

def pair : Law (X × Θ) where
  w y := ρ.w y.1 * κ.w y.2
  nonneg y := mul_nonneg (ρ.nonneg _) (κ.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum,κ.total,ρ.total]

theorem pair_snd (A : Θ → Prop) :
    (ρ.pair κ).mass (fun y => A y.2) = κ.mass A := by
  rw [mass, Fintype.sum_prod_type]
  simp only [pair, ← mul_ite_zero, ← mul_sum, ← sum_mul, ρ.total, one_mul]
  rfl

theorem pair_section (x : X) (A : Θ → Prop) :
    (ρ.pair κ).mass (fun y => y.1 = x ∧ A y.2) = ρ.w x * κ.mass A := by
  rw [mass, Fintype.sum_prod_type, sum_eq_single x]
  · simp [pair,mass,mul_sum]
  · intro u _ hu
    simp [hu]
  · simp

theorem posterior_mass {Ω : Type*} [Fintype Ω] (μ : Law Ω) (E A : Ω → Prop)
    (he : 0 < μ.mass E) :
    (μ.posterior E).mass A = μ.mass (fun x => E x ∧ A x) / μ.mass E := by
  rw [eq_div_iff he.ne',mul_comm, mass, mass, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases ha : A x
  · simp only [ha, if_true, and_true]
    exact μ.posterior_weight E x
  · simp [ha]

/-- The old observation t is not frozen with the source and noise.
Changing the angle is allowed to change every spatial conditional weight. -/
theorem pair_fibre (g : Θ → H) {x : X} {a : Θ} (hp : 0 < (ρ.pair κ).w (x,a))
    (A : Θ → Prop) :
    ((ρ.pair κ).fibre (fun y => (y.1,g y.2)) (x,g a)).mass (fun y => A y.2) =
      (κ.fibre g (g a)).mass A := by
  have hx : 0 < ρ.w x :=
    lt_of_le_of_ne (ρ.nonneg x) (fun h => by simp [pair,← h] at hp)
  have ha : 0 < κ.w a :=
    lt_of_le_of_ne (κ.nonneg a) (fun h => by simp [pair,← h] at hp)
  have he : 0 < (ρ.pair κ).mass (fun y => (y.1, g y.2) = (x, g a)) :=
    (ρ.pair κ).mass_of_mem _ hp rfl
  rw [fibre, fibre, posterior_mass _ _ _ he, posterior_mass _ _ _ (κ.massAt_pos g ha)]
  simp only [Prod.mk.injEq, and_assoc]
  rw [ρ.pair_section κ x (fun t => g t = g a ∧ A t), ρ.pair_section κ x (fun t => g t = g a),
    mul_div_mul_left _ _ hx.ne']

end Law

end SpreadProjections
