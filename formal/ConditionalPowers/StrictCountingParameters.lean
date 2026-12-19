import Mathlib.Tactic
noncomputable section
namespace ConditionalPowers.StrictCountingParameters
/-- Fix the first dimension loss before choosing the compact family.
The two clocks and copy count may depend on that family, not on its
selected member, terminal scale or test-ball center. -/
theorem choose (k l:ℕ) (hk:0<k) (hl:0<l) (δ η:ℝ) (hδ:0<δ) (hη:0<η) :
    ∃ γ:ℝ,0<γ ∧ 2*(l:ℝ)*γ<η/4 ∧ ∃ ρ:ℝ,0<ρ ∧ ρ<(k:ℝ)/2 ∧ ρ≤γ/4*δ/8 ∧
      ∃ τ:ℝ,0<τ ∧ τ≤γ/8 ∧ (k:ℝ)*τ≤γ/4*δ/8 := by
  let γ:=η/(16*(l:ℝ))
  have hl':0<(l:ℝ):=by exact_mod_cast hl
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have hg:0<γ:=by dsimp [γ];positivity
  have loss:2*(l:ℝ)*γ=η/8:=by dsimp [γ];field_simp;ring
  let b:=γ/4*δ/8
  have hb:0<b:=by dsimp [b];positivity
  let ρ:=min ((k:ℝ)/4) (b/2)
  let τ:=min (γ/16) (b/(2*(k:ℝ)))
  refine ⟨γ,hg,loss.trans_lt (by linarith),ρ,lt_min (by positivity) (by positivity),?_,?_,τ,lt_min (by positivity) (by positivity),?_,?_⟩
  · exact (min_le_left ..).trans_lt (by linarith)
  · exact (min_le_right ..).trans (show b/2≤b by linarith)
  · exact (min_le_left ..).trans (by linarith)
  · have h:(k:ℝ)*(b/(2*k))=b/2:=by field_simp
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) hk'.le).trans (h.le.trans (show b/2≤b by linarith))
#print axioms choose
end ConditionalPowers.StrictCountingParameters
