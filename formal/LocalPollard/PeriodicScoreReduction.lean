import LocalPollard.PeriodicScore
import LocalPollard.PeriodicScoreFaces

/-! Exact maxima over the entire cube of input and test arc lengths. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

/-- All values realized by the three lengths on the closed cube. -/
def cubeScores (F : ℝ → ℝ → ℝ → ℝ) : Set ℝ :=
  {r | ∃ p ∈ Icc (0 : ℝ) 1, ∃ q ∈ Icc (0 : ℝ) 1, ∃ a ∈ Icc (0 : ℝ) 1, F p q a = r}

def allScores (F : ℝ → ℝ → ℝ → ℝ → ℝ) : Set ℝ :=
  {r | ∃ θ ∈ Icc (0 : ℝ) 1, r ∈ cubeScores (F θ)}

variable {θ z v w p q a : ℝ}

/-- Every reduced configuration already comes from the central face. -/
theorem Feasible.realize (hf : Feasible z v w) (hθ : 0 ≤ θ) :
    v ∈ Icc (0 : ℝ) 1 ∧ w ∈ Icc (0 : ℝ) 1 ∧ 1+2*z-v-w ∈ Icc (0 : ℝ) 1 ∧
    Represents θ v w (1+2*z-v-w) z v w := by
  obtain ⟨hz,hv,hw,hs⟩ := hf
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hz.trans hv,by linarith only [hw,hs]⟩
  have hw' : w ∈ Icc (0 : ℝ) 1 := ⟨hz.trans hw,by linarith only [hv,hs]⟩
  have ha : 1+2*z-v-w ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hs,hz],by linarith only [hv,hw]⟩
  exact ⟨hv',hw',ha,represents_central hθ hv' hw' ha hz hv hw
    (by linarith only [hs]) (by ring)⟩

theorem leading_set (hθ : 0 ≤ θ) :
    cubeScores (leading θ) = scoreSet (pairScore θ) := by
  ext r
  constructor
  · rintro ⟨p,hp,q,hq,a,ha,rfl⟩
    obtain ⟨z,v,w,hr⟩ := represent hθ hp hq ha
    exact ⟨z,v,w,hr.1,hr.2.1.symm⟩
  · rintro ⟨z,v,w,hf,rfl⟩
    obtain ⟨hv,hw,ha,hr⟩ := hf.realize hθ
    exact ⟨v,hv,w,hw,1+2*z-v-w,ha,hr.2.1⟩

theorem shortLeading_set (hθ : 0 ≤ θ) :
    cubeScores (shortLeading θ) = scoreSet (adjustedScore θ) := by
  ext r
  constructor
  · rintro ⟨p,hp,q,hq,a,ha,rfl⟩
    obtain ⟨z,v,w,hr⟩ := represent hθ hp hq ha
    exact ⟨z,v,w,hr.1,hr.short.symm⟩
  · rintro ⟨z,v,w,hf,rfl⟩
    obtain ⟨hv,hw,ha,hr⟩ := hf.realize hθ
    exact ⟨v,hv,w,hw,1+2*z-v-w,ha,hr.short⟩

theorem leading_isGreatest (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsGreatest (cubeScores (leading θ)) (periodValue θ) := by
  rw [leading_set hθ.1]
  exact pair_isGreatest hθ

theorem shortLeading_isGreatest (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsGreatest (cubeScores (shortLeading θ)) (shortValue θ) := by
  rw [shortLeading_set hθ.1]
  exact adjusted_isGreatest hθ

theorem leading_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    leading θ p q a ≤ periodValue θ :=
  (leading_isGreatest hθ).2 ⟨p,hp,q,hq,a,ha,rfl⟩

theorem shortLeading_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    shortLeading θ p q a ≤ shortValue θ :=
  (shortLeading_isGreatest hθ).2 ⟨p,hp,q,hq,a,ha,rfl⟩

theorem leading_at_point (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let x := periodPoint θ
    leading θ (1-x) (1-x) (1-2*x) = periodValue θ := by
  have hx := periodPoint_mem hθ
  have hf : Feasible (1-2*periodPoint θ) (1-periodPoint θ) (1-periodPoint θ) :=
    ⟨by linarith only [hx.2], by linarith only [hx.1], by linarith only [hx.1], by linarith⟩
  obtain ⟨_,_,_,hr⟩ := hf.realize hθ.1
  rw [show 1+2*(1-2*periodPoint θ)-(1-periodPoint θ)-(1-periodPoint θ) =
    1-2*periodPoint θ by ring] at hr
  dsimp only
  rw [hr.2.1,pairScore,← two_mul,wing_at_edge hθ.1 hx.2,periodScore_at_point hθ]

theorem shortLeading_at_point (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let z := shortPoint θ
    shortLeading θ ((1+z)/2) ((1+z)/2) z = shortValue θ := by
  have hz := shortPoint_mem hθ
  have hf : Feasible (shortPoint θ) ((1+shortPoint θ)/2) ((1+shortPoint θ)/2) :=
    ⟨hz.1,by linarith only [hz.2],by linarith only [hz.2],by linarith⟩
  obtain ⟨_,_,_,hr⟩ := hf.realize hθ.1
  rw [show 1+2*shortPoint θ-(1+shortPoint θ)/2-(1+shortPoint θ)/2 =
    shortPoint θ by ring] at hr
  dsimp only
  rw [hr.short, adjusted_at_edge, shortScore_at_point hθ]

theorem leading_global :
    IsGreatest (allScores leading) ((51*Real.sqrt 17-107)/1024) := by
  constructor
  · refine ⟨periodTheta,periodTheta_mem,?_⟩
    change periodPeak ∈ cubeScores (leading periodTheta)
    rw [← periodValue_at_peak]
    exact (leading_isGreatest periodTheta_mem).1
  · rintro _ ⟨θ,hθ,hr⟩
    exact ((leading_isGreatest hθ).2 hr).trans (periodValue_le θ)

theorem shortLeading_global :
    IsGreatest (allScores shortLeading) (1/16) := by
  constructor
  · have h : (3/8 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
    exact ⟨3/8,h,shortValue_at_peak ▸ (shortLeading_isGreatest h).1⟩
  · rintro _ ⟨θ,hθ,hr⟩
    exact ((shortLeading_isGreatest hθ).2 hr).trans (shortValue_le hθ.2)

end LocalPollard.PeriodicScore
