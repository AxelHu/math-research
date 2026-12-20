import ThreeIndicators.Extremal

/-! Completing squares in the six assignment orders identifies every equality case. -/

noncomputable section
namespace ThreeIndicators

def deviation (t : ℝ) (p : Loads) :=
  2*(p.front-t*g₁)^2 + (p.next-t*g₂)^2 + (p.alt-t*g₂)^2 + 2*(p.back-t*g₃)^2

theorem deviation_nonneg (t : ℝ) (p : Loads) : 0 ≤ deviation t p := by
  unfold deviation
  positivity

theorem deviation_zero {t : ℝ} {p : Loads} (h : deviation t p ≤ 0) :
    p.front = t*g₁ ∧ p.next = t*g₂ ∧ p.back = t*g₃ := by
  unfold deviation at h
  have a := sq_nonneg (p.front-t*g₁)
  have b := sq_nonneg (p.next-t*g₂)
  have c := sq_nonneg (p.alt-t*g₂)
  have d := sq_nonneg (p.back-t*g₃)
  refine ⟨?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith

theorem deviation_bound {p q r : Loads} {D : ℝ} (h : Covers D p q r) (t : ℝ) :
    deviation t p + deviation t q + deviation t r ≤
      6*D - 2*t*moment p q r + 6*t^2*gain := by
  rw [← gain_sum]
  unfold deviation moment
  linarith only [h.ijk,h.ikj,h.jki,h.jik,h.kij,h.kji]

variable {x y z D t : ℝ} {m : Masses}

theorem recover_masses (hx : 0 < x) (hp : deviation t (loads x x x m) ≤ 0)
    (hq : deviation t (loads x x x m.rotate) ≤ 0)
    (hr : deviation t (loads x x x m.rotate.rotate) ≤ 0) :
    m = optimal (t/x) := by
  obtain ⟨hf,ha,hi⟩ := deviation_zero hp
  obtain ⟨_,hb,hj⟩ := deviation_zero hq
  obtain ⟨_,hc,hk⟩ := deviation_zero hr
  cases m
  simp only [loads,Masses.rotate] at hf ha hi hb hj hc hk
  simp only [optimal,Masses.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> linarith only [hf,ha,hi,hb,hj,hc,hk]

theorem diagonal_rigidity (hx : 0 < x) (hd : 0 < D) (hi : 0 ≤ m.i)
    (h : assignmentBound D x x x m) (he : (score x x x m)^2 / D = gain) :
    ∃ k > 0, m = optimal k := by
  let t := score x x x m / gain
  have ht : t*gain = score x x x m := div_mul_cancel₀ _ gain_pos.ne'
  have ht₂ : t^2*gain = D := by
    rw [div_eq_iff hd.ne'] at he
    apply mul_left_cancel₀ gain_pos.ne'
    rw [← he,← ht]
    ring
  have hδ := deviation_bound h t
  rw [score_moment hx,← ht,← ht₂] at hδ
  have hp := deviation_nonneg t (loads x x x m)
  have hq := deviation_nonneg t (loads x x x m.rotate)
  have hr := deviation_nonneg t (loads x x x m.rotate.rotate)
  have hm := recover_masses (m := m) (t := t) hx (by linarith only [hδ,hq,hr])
    (by linarith only [hδ,hp,hr]) (by linarith only [hδ,hp,hq])
  refine ⟨t/x,?_,hm⟩
  rw [hm] at hi
  change 0 ≤ t/x*g₃ at hi
  have htx := nonneg_of_mul_nonneg_left hi masses_positive.1
  rcases lt_or_eq_of_le htx with htx|htx
  · exact htx
  · have hz : t = 0 := (div_eq_zero_iff.mp htx.symm).resolve_right hx.ne'
    rw [hz] at ht₂
    norm_num at ht₂
    exact False.elim (hd.ne ht₂)

theorem finite_rigidity (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hd : 0 < D) (hi : 0 ≤ m.i) (h : assignmentBound D x y z m)
    (he : (score x y z m)^2 / D = gain) :
    x = y ∧ y = z ∧ ∃ k > 0, m = optimal k := by
  obtain ⟨rfl,rfl⟩ := equal_forced hz hyz hxy hd h he
  exact ⟨rfl,rfl,diagonal_rigidity hz hd hi h he⟩

end ThreeIndicators
