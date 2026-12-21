import LocalPollard.PeriodicScoreJensen

/-! The triangular-weight primitive and the full-period reduction. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

/-- Primitive normalized to vanish at zero for nonnegative phase. -/
def primitive (θ s : ℝ) : ℝ :=
  (θ*(1-θ)-θ*(1-s)^2+(max (θ-s) 0)^2)/2

variable {θ s t z v w x : ℝ}

theorem primitive_left (h : s ≤ θ) :
    primitive θ s = (1-θ)*s^2/2 := by
  rw [primitive, max_eq_left (sub_nonneg.mpr h)]
  ring

theorem primitive_right (h : θ ≤ s) :
    primitive θ s = (θ*(1-θ)-θ*(1-s)^2)/2 := by
  rw [primitive, max_eq_right (sub_nonpos.mpr h)]
  ring

theorem primitive_zero (hθ : 0 ≤ θ) : primitive θ 0 = 0 := by
  rw [primitive_left hθ]
  ring

private theorem primitive_left_mono (hθ : θ ≤ 1) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ θ) :
    primitive θ s ≤ primitive θ t := by
  rw [primitive_left (hst.trans ht), primitive_left ht]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst 2)
    (sub_nonneg.mpr hθ)) (by norm_num)

private theorem primitive_right_mono (hθ : 0 ≤ θ) (hs : θ ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    primitive θ s ≤ primitive θ t := by
  rw [primitive_right hs, primitive_right (hs.trans hst)]
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_sub_left hst 1) 2
  linarith only [mul_le_mul_of_nonneg_left hsq hθ]

theorem primitive_mono (hθ : θ ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    primitive θ s ≤ primitive θ t := by
  rcases le_total t θ with h|h
  · exact primitive_left_mono hθ.2 hs hst h
  rcases le_total θ s with k|k
  · exact primitive_right_mono hθ.1 k hst ht
  exact (primitive_left_mono hθ.2 hs k le_rfl).trans
    (primitive_right_mono hθ.1 le_rfl h ht)

theorem primitive_abs (hθ : 0 ≤ θ) (s : ℝ) :
    primitive θ |s| = primitive θ s - (max (-s-θ) 0)^2/2 := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs, max_eq_right (by linarith only [hs,hθ] : -s-θ ≤ 0)]
    ring
  rw [abs_of_nonpos hs, primitive_left (hs.trans hθ)]
  rcases le_total (-s) θ with h|h
  · rw [primitive_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [primitive_right h, max_eq_left (sub_nonneg.mpr h)]
  ring

/-- The two endpoint formulas for H agree even when v is less than 2z. -/
theorem wing_primitive (hθ : 0 ≤ θ) (z v : ℝ) :
    2*wing θ z v = primitive θ v - primitive θ |v-2*z| := by
  rw [primitive_abs hθ]
  unfold wing penalty primitive
  rw [show θ-(v-2*z) = 2*z+θ-v by ring, show -(v-2*z)-θ = 2*z-θ-v by ring]
  ring

theorem period_primitive (θ x : ℝ) :
    periodScore θ x = primitive θ (1-x) - primitive θ (1-3*x) := by
  unfold periodScore primitive
  rw [show θ-(1-x) = x+θ-1 by ring, show θ-(1-3*x) = 3*x+θ-1 by ring]
  ring

theorem wing_at_edge (hθ : 0 ≤ θ) (hx : x ≤ 1/3) :
    2*wing θ (1-2*x) (1-x) = periodScore θ x := by
  rw [wing_primitive hθ, period_primitive,
    abs_of_nonpos (by linarith only [hx] : 1-x-2*(1-2*x) ≤ 0),
    show -(1-x-2*(1-2*x)) = 1-3*x by ring]

/-- At a fixed midpoint v the lower endpoint is at least max(0,3v-2). -/
theorem wing_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hz : 0 ≤ z) (hl : z ≤ v)
    (hu : 2*v ≤ 1+z) : 2*wing θ z v ≤ periodValue θ := by
  rw [wing_primitive hθ.1]
  have hv : v ≤ 1 := by linarith only [hl,hu]
  have hLower : |v-2*z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hz,hl,hv]
  rcases le_total v (2/3) with hs|hs
  · refine le_trans ?_ (periodScore_le hθ (by norm_num : (0 : ℝ) ≤ 1/3))
    rw [period_primitive]
    exact sub_le_sub
      (primitive_mono hθ (hz.trans hl) (by linarith only [hs]) (by norm_num))
      (primitive_mono hθ (by norm_num) (by linarith only [abs_nonneg (v-2*z)]) hLower)
  refine le_trans ?_ (periodScore_le hθ (sub_nonneg.mpr hv))
  rw [period_primitive, sub_sub_cancel]
  exact sub_le_sub_left (primitive_mono hθ (by linarith only [hs])
    (by linarith only [neg_le_abs (v-2*z),hu]) hLower) _

theorem pairScore_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hf : Feasible z v w) :
    pairScore θ z v w ≤ periodValue θ := by
  apply (pairScore_midpoint hθ.1 hf).trans
  exact wing_le hθ hf.1 (by linarith only [hf.2.1,hf.2.2.1])
    (by linarith only [hf.2.2.2])

theorem pair_isGreatest (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsGreatest (scoreSet (pairScore θ)) (periodValue θ) := by
  constructor
  · let u := periodPoint θ
    have hu : u ∈ Icc (0 : ℝ) (1/3) := periodPoint_mem hθ
    refine ⟨1-2*u, 1-u, 1-u, ⟨by linarith only [hu.2], by linarith only [hu.1],
      by linarith only [hu.1], by linarith⟩, ?_⟩
    rw [pairScore, ← two_mul, wing_at_edge hθ.1 hu.2]
    exact periodScore_at_point hθ
  · rintro _ ⟨z,v,w,hf,rfl⟩
    exact pairScore_le hθ hf

end LocalPollard.PeriodicScore
