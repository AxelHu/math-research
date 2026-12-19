import ObservedBands.Visible.Strips

/-! Account for the ambient frequency Jacobian, the energy scale
and the number of strips. The final exponent is independent of the
number of surviving prefixes and cells. -/

noncomputable section
namespace Visible
open Real

variable {M β τ δ γ ε J : ℝ} {N : ℕ}

theorem wide_factor (hm : 1≤M) (hγ : 0≤γ) (hn : (N:ℝ)≤J*M^γ) :
    2*(N:ℝ)+1 ≤ (2*J+1)*M^γ := by
  linarith only [hn,one_le_rpow hm hγ]

theorem decay_one (hm : 1≤M) (hβ : 4*τ≤β) (k : ℝ) :
    M^k*M^(-k+τ)*M^(-β)*M^(2*τ) ≤ M^(-τ) := by
  have hp := zero_lt_one.trans_le hm
  simp only [←Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hm (by linarith only [hβ])

theorem decay_two (hm : 1≤M) (h : 3*τ+γ+ε≤3*δ) (k : ℝ) :
    M^k*M^ε*M^γ*M^(-k-3*δ)*M^(2*τ) ≤ M^(-τ) := by
  have hp := zero_lt_one.trans_le hm
  simp only [←Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hm (by linarith only [h])

def bound (A B J D : ℝ) := 2*D*(A+2*(2*J+1)*B)

theorem combined_decay {A B D w q k : ℝ} (hm : 1≤M) (hγ : 0≤γ)
    (ha : 0≤A) (hb : 0≤B) (hd : 0≤D) (hj : 0≤J) (hw : 0≤w)
    (hn : (N:ℝ)≤J*M^γ) (hq : q≤M^ε)
    (hβ : 4*τ≤β) (he : 3*τ+γ+ε≤3*δ) :
    M^k*(2*(A*M^(-k+τ)*M^(-β)+q*(2*((2*(N:ℝ)+1)*(B*M^(-k-3*δ)))))*
      (w*(D*M^(2*τ)))) ≤ bound A B J D*w*M^(-τ) := by
  have hp := zero_lt_one.trans_le hm
  calc
    _ ≤ M^k*(2*(A*M^(-k+τ)*M^(-β)+M^ε*(2*(((2*J+1)*M^γ)*(B*M^(-k-3*δ)))))*
      (w*(D*M^(2*τ)))) := by
      have h := wide_factor hm hγ hn
      gcongr
    _ = 2*D*w*(A*(M^k*M^(-k+τ)*M^(-β)*M^(2*τ)) +
          2*(2*J+1)*B*(M^k*M^ε*M^γ*M^(-k-3*δ)*M^(2*τ))) := by ring
    _ ≤ 2*D*w*(A*M^(-τ)+2*(2*J+1)*B*M^(-τ)) := by
      have h₁ := decay_one hm hβ k
      have h₂ := decay_two hm he k
      gcongr
    _ = _ := by unfold bound; ring

theorem choose_decay (hb : 0<β) (h : γ+ε<3*δ) :
    ∃ τ : ℝ, 0<τ ∧ 4*τ≤β ∧ 3*τ+γ+ε≤3*δ := by
  let τ := min (β/4) ((3*δ-(γ+ε))/3)
  have hp : 0<τ := lt_min (by positivity) (div_pos (sub_pos.mpr h) (by norm_num))
  have h₁ : τ ≤ β/4 := min_le_left _ _
  have h₂ : τ ≤ (3*δ-(γ+ε))/3 := min_le_right _ _
  exact ⟨τ,hp,by linarith only [h₁],by linarith only [h₂]⟩

end Visible
