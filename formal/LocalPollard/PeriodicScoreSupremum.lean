import LocalPollard.PeriodicScoreWindow

/-! Quantitative bounds for the finite-dimensional two-layer suprema.
The error is uniform in the phase, including the endpoints. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

variable {θ h : ℝ}

theorem exactRatio_witness (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) :
    let x := periodPoint θ
    periodValue θ - 3*h/2 ≤ exactRatio θ h (1-x) (1-x) (1-2*x) := by
  have hx := periodPoint_mem hθ
  have hp : 1-periodPoint θ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have ha : 1-2*periodPoint θ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have he := (exact_error hθ ⟨hh.1.le,hh.2⟩ hp hp ha).1
  rw [leading_at_point hθ] at he
  dsimp only
  apply (le_div_iff₀ hh.1).mpr
  linarith only [he]

theorem shortRatio_witness (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) :
    let z := shortPoint θ
    shortValue θ - 25*h/16 ≤ shortRatio θ h ((1+z)/2) ((1+z)/2) z := by
  have hz := shortPoint_mem hθ
  have hp : (1+shortPoint θ)/2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  obtain ⟨hr,hu,hd⟩ := shortPeriod_bounds hθ ⟨hh.1.le,hh.2⟩
  have hwin : shortPoint θ + θ*h ≤ 1 := by
    linarith only [(shortPoint_feasible hθ).2,mul_le_of_le_one_right hθ.1 hh.2]
  have he := (unsaturated_error hθ hr hp hp hz).1
  rw [shortLeading_at_point hθ] at he
  have hc := mul_le_mul_of_nonneg_left (shortValue_le hθ.2) (sub_nonneg.mpr hu)
  dsimp only
  rw [shortRatio,window_unsaturated hθ.1 hh.1.le hwin]
  apply (le_div_iff₀ hh.1).mpr
  linarith only [he,hc,hd,pow_le_pow_left₀ hr.1 hu 2]

theorem exact_sup_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) :
    sSup (cubeScores (exactRatio θ h)) ∈
      Icc (periodValue θ - 3*h/2) (periodValue θ + 5*h/4) := by
  let x := periodPoint θ
  have hx : x ∈ Icc (0 : ℝ) (1/3) := periodPoint_mem hθ
  have hp : 1-x ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have ha : 1-2*x ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hm : exactRatio θ h (1-x) (1-x) (1-2*x) ∈ cubeScores (exactRatio θ h) :=
    ⟨_,hp,_,hp,_,ha,rfl⟩
  have hu : periodValue θ + 5*h/4 ∈ upperBounds (cubeScores (exactRatio θ h)) := by
    rintro _ ⟨p,hp',q,hq',a,ha',rfl⟩
    exact exactRatio_le hθ hh hp' hq' ha'
  exact ⟨(exactRatio_witness hθ hh).trans (le_csSup ⟨_,hu⟩ hm),csSup_le ⟨_,hm⟩ hu⟩

theorem short_sup_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) :
    sSup (cubeScores (shortRatio θ h)) ∈
      Icc (shortValue θ - 25*h/16) (shortValue θ + 7*h/4) := by
  let z := shortPoint θ
  have hz : z ∈ Icc (0 : ℝ) 1 := shortPoint_mem hθ
  have hp : (1+z)/2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hm : shortRatio θ h ((1+z)/2) ((1+z)/2) z ∈ cubeScores (shortRatio θ h) :=
    ⟨_,hp,_,hp,_,hz,rfl⟩
  have hu : shortValue θ + 7*h/4 ∈ upperBounds (cubeScores (shortRatio θ h)) := by
    rintro _ ⟨p,hp',q,hq',a,ha',rfl⟩
    exact shortRatio_le hθ hh hp' hq' ha'
  exact ⟨(shortRatio_witness hθ hh).trans (le_csSup ⟨_,hu⟩ hm),csSup_le ⟨_,hm⟩ hu⟩

theorem exact_uniform (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) :
    |sSup (cubeScores (exactRatio θ h)) - periodValue θ| ≤ 3*h/2 := by
  obtain ⟨hl,hu⟩ := exact_sup_bounds hθ hh
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu,hh.1]⟩

theorem short_uniform (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) :
    |sSup (cubeScores (shortRatio θ h)) - shortValue θ| ≤ 7*h/4 := by
  obtain ⟨hl,hu⟩ := short_sup_bounds hθ hh
  exact abs_le.mpr ⟨by linarith only [hl,hh.1],by linarith only [hu]⟩

end LocalPollard.PeriodicScore
