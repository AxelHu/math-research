module

public import FourResults.Repetition

@[expose] public section

/-!
# The logarithmic normalization of the rank formula

FourClasses stores the minimum image order. Taking its binary logarithm
gives the real-valued rank in the paper.
-/

noncomputable section

namespace FourResults

open Finset FourGame FourAnalysis FourLower
open scoped BigOperators ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G] {D : Diagonal G}
    {F : Pairing G} {s q : G × G → Angle} {B : Fin 4 → Pairing G}

def logRank (D : Diagonal G) (F : Pairing G) : ℝ :=
  Real.log (FourClasses.rho D F) / Real.log 2

theorem rank_value (ha : FourClasses.Admissible D F) :
    FourClasses.value (FourClasses.rho D F) = (2 : ℝ) ^ (-logRank D F / 4) := by
  have hn : (2 : ℝ) ^ logRank D F = (FourClasses.rho D F : ℝ) := by
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    rw [logRank,Real.rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ hl]
    exact Real.exp_log (Nat.cast_pos.mpr (FourClasses.rho_pos ha))
  obtain ⟨P,Q,_,_,he⟩ := FourClasses.rho_cross_spec ha
  rw [show -logRank D F / 4 = -(logRank D F * ((1/2)*(1/2))) by ring,
    Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), hn, ← he,
    FourClasses.value_sq, Real.sqrt_inv, Nat.cast_pow, Real.rpow_mul (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity)]

theorem all_quadratic (hb : FourClasses.Polarizes D F B) (hq : Refines (D.table B).total q) :
    IsGreatest {v : ℝ | ∃ p t r u : G → ℂ,
      Quadratic p ∧ Quadratic t ∧ Quadratic r ∧ Quadratic u ∧
      bias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v (phase ∘ q) p t r u = v}
      ((2 : ℝ) ^ (-logRank D F / 4)) := by
  rw [← rank_value hb.admissible]
  refine ⟨FourClasses.exact_attained hb hq,?_⟩
  rintro _ ⟨p,t,r,u,hp,ht,hr,hu,rfl⟩
  exact FourClasses.exact_upper hb hq hp ht hr.bounded hu.bounded

theorem rank_lower (hs : FourClasses.Represents D F s) (hz : ∀ x, s x + s x = 0) :
    (2 : ℝ) ^ (-logRank D F / 4) ≤ score D s :=
  (rank_value hs.admissible).symm.le.trans (score_lower hs hz)

theorem eighth (x : ℝ) : (2 : ℝ) ^ (-3 - x/4) = (2 : ℝ) ^ (-x/4) / 8 := by
  rw [show -3 - x/4 = -x/4 + -((3 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast,
    div_eq_mul_inv]
  norm_num [div_eq_mul_inv]

theorem rank_sign_lower (hs : FourClasses.Represents D F s) (hz : ∀ x, s x + s x = 0)
    {μ : G × G → ℝ} (hm : ∑ x, μ x = 1) :
    (2 : ℝ) ^ (-3 - logRank D F / 4) ≤ realScore D s μ := by
  rw [eighth]
  exact (div_le_div_of_nonneg_right (rank_lower hs hz) (by norm_num)).trans (real_lower hs hz hm)

theorem repeated_rank_witness {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (hs : FourClasses.Represents D F s) (hz : ∀ x, s x + s x = 0)
    {μ : (I → G) × (I → G) → ℝ} (hm : ∑ x, μ x = 1) :
    let E := FourClasses.copies I D
    let t := FourClasses.repeated I s
    ∃ a b r u : (I → G) → ℂ, Signs a ∧ Signs b ∧ Signs r ∧ Signs u ∧
      (2 : ℝ) ^ (-3 - logRank D F / 4) ≤
        ‖∑ x, (μ x : ℂ) * (a x.1 * (cis (t x) * (b x.2 * (r (E.u x) * u (E.v x)))))‖ := by
  let E := FourClasses.copies I D
  let t := FourClasses.repeated I s
  have hi := (div_le_div_of_nonneg_right (rank_lower hs hz) (by norm_num : (0 : ℝ) ≤ 8)).trans
    (repeated_real I hs hz hm)
  obtain ⟨a,b,r,u,ha,hb,hr,hu,he⟩ := sign_max (AddMonoidHom.fst _ _) (AddMonoidHom.snd _ _)
    E.u E.v (weighted μ (cis ∘ t))
  rw [weighted_bias] at he
  exact ⟨a,b,r,u,ha,hb,hr,hu,((eighth _).le.trans hi).trans_eq he.symm⟩

end FourResults
