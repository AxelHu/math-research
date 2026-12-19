import ConditionalPowers.WindowIteration
import ConditionalPowers.PhysicalSimilarityCriterion
import Mathlib.Tactic
noncomputable section
open Real
namespace ConditionalPowers.OriginalRationalWindows
open WindowIteration
/-- Any fixed number of squaring windows fits a single finite list of
rational transfer exponents, below an arbitrarily prescribed threshold.
The lost initial mass and all gains in the inner scales are therefore
genuine powers of the outer frequency. -/
theorem choose (L:ℕ) (δ:ℝ) (hδ:0<δ):
    ∃ v:ℚ,0<v ∧ ∃ u:ℕ→ℚ,(∀ i≤L,0<u i ∧ (u i:ℝ)<1/2 ∧ (u i:ℝ)<δ) ∧
      (∀ A:ℝ,0<A → ∀ i,scale (A^(v:ℝ)) i=A^((u i:ℝ)/2)) ∧
      ∀ A:ℝ,0<A → ∀ c:ℝ,(A^(v:ℝ))^(-c)=A^(-((v:ℝ)*c)) := by
  have hp:0<(2:ℝ)*2^L:=by positivity
  obtain ⟨v,hv,hv'⟩:=exists_rat_btwn (show 0<min (1/2:ℝ) δ/(2*2^L) from div_pos (lt_min (by norm_num) hδ) hp)
  have hvQ:0<v:=by exact_mod_cast hv
  let u:=fun i:ℕ=>(2:ℚ)*v*2^i
  refine ⟨v,hvQ,u,?_,?_,?_⟩
  · intro i hi
    have hP:(2:ℝ)^i≤2^L:=pow_le_pow_right₀ (by norm_num) hi
    have hLT:2*(v:ℝ)*2^i<min (1/2:ℝ) δ:=
      (mul_le_mul_of_nonneg_left hP (by positivity : 0≤2*(v:ℝ))).trans_lt (by linarith only [(lt_div_iff₀ hp).mp hv'])
    have hU:(u i:ℝ)=2*(v:ℝ)*2^i:=by dsimp only [u];push_cast;rfl
    exact ⟨by dsimp only [u];positivity,(hU ▸ hLT.trans_le (min_le_left ..)),(hU ▸ hLT.trans_le (min_le_right ..))⟩
  · intro A hA i
    unfold scale;rw [←Real.rpow_natCast,←Real.rpow_mul hA.le]
    congr 1;dsimp only [u];push_cast;ring
  · intro A hA c;rw [←Real.rpow_mul hA.le,mul_neg]
#print axioms choose
end ConditionalPowers.OriginalRationalWindows
