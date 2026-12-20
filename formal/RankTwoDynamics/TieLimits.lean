import RankTwoDynamics.PhaseComparison

/-! The exact time constants when the largest mass occurs at least
twice. Bounds in the proof use no control of a fourth moment and
are uniform with respect to the number of smaller atoms. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross Filter Topology Finset

theorem reciprocal_limit {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (he : Tendsto (fun n => (a (n+1))⁻¹ - (a n)⁻¹) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*a n) atTop (𝓝 c⁻¹) := by
  have hinit : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (a 0)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)).mul_const
        (a 0)⁻¹
  have hz : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (a n)⁻¹) atTop (𝓝 c) := by
    have ht := he.cesaro.add hinit
    simp only [sum_range_sub (fun i => (a i)⁻¹), mul_sub, sub_add_cancel, add_zero] at ht
    exact ht
  simpa [mul_comm] using hz.inv₀ hc.ne'

namespace Evolution

variable {m η : ℝ} {a r p : ℕ → ℝ} (E : Evolution m η a r p)

include E

theorem total_limit {A : ℝ} (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto r atTop (𝓝 (m*A)) := by
  have ht := ((E.rel_zero.const_add m).mul ha).congr'
    (Eventually.of_forall (fun n => (E.rel_total n).symm))
  simpa only [add_zero] using ht

theorem vanish (hm : 1 < m) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto r atTop (𝓝 0) := by
  obtain ⟨A, _, ha⟩ := E.atom_limit
  have hr := E.total_limit ha
  have he : Tendsto (fun n => a (n+1)) atTop (𝓝 (A*(1-m*A+A))) :=
    (ha.mul ((hr.const_sub 1).add ha)).congr' (Eventually.of_forall (fun n => (E.atom n).symm))
  have hh : A = A*(1-m*A+A) := tendsto_nhds_unique (ha.comp (tendsto_add_atTop_nat 1)) he
  have hz : A = 0 := by
    by_contra hne
    linarith only [hh, mul_pos (sub_pos.mpr hm) (sq_pos_of_ne_zero hne)]
  rw [hz] at ha hr
  rw [mul_zero] at hr
  exact ⟨ha, hr⟩

theorem reciprocal (n : ℕ) :
    (a (n+1))⁻¹ - (a n)⁻¹ = (m-1+relative m a r n)/(1-r n+a n) := by
  rw [E.atom n]
  have hc := (E.multiplier n).1.ne'
  have ha := (E.positive n).ne'
  field_simp
  linarith only [E.rel_product n]

theorem scaled (hm : 1 < m) :
    Tendsto (fun n : ℕ => (n:ℝ)*a n) atTop (𝓝 ((m-1)⁻¹)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)*r n) atTop (𝓝 (m/(m-1))) := by
  obtain ⟨ha, hr⟩ := E.vanish hm
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*a n) atTop (𝓝 ((m-1)⁻¹)) := by
    apply reciprocal_limit (sub_pos.mpr hm)
    simp_rw [E.reciprocal]
    simpa only [add_zero, sub_zero, div_one] using
      (E.rel_zero.const_add (m-1)).div ((hr.const_sub 1).add ha) (by norm_num)
  refine ⟨ht, ?_⟩
  rw [div_eq_mul_inv]
  have hh := (E.rel_zero.const_add m).mul ht
  rw [add_zero] at hh
  refine hh.congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [show (n:ℝ)*r n = (n:ℝ)*((m+relative m a r n)*a n) from
    congrArg (fun v => (n:ℝ)*v) (E.rel_total n)]
  ring

theorem bounds (n : ℕ) : r n*(r n - a n) ≤ p n ∧ p n ≤ r n^2 - m*a n^2 := by
  have hh := E.diagonal n
  have hb := (min_le_left ((1-η)*a n) (r n-m*a n)).trans
    (mul_le_of_le_one_left (E.positive n).le (sub_le_self _ E.gap.le))
  have hq := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (E.capacity n))
  exact ⟨by linarith only [hh.2, hq], sub_nonneg.mp hh.1⟩

theorem scaled_cross (hm : 1 < m) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*p n) atTop (𝓝 (m/(m-1))) := by
  obtain ⟨ha, hr⟩ := E.scaled hm
  have hl := hr.mul (hr.sub ha)
  have hu := (hr.pow 2).sub ((ha.pow 2).const_mul m)
  have hne := (sub_pos.mpr hm).ne'
  rw [show m/(m-1)*(m/(m-1)-(m-1)⁻¹) = m/(m-1) by field_simp] at hl
  rw [show (m/(m-1))^2-m*((m-1)⁻¹)^2 = m/(m-1) by field_simp] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · linarith only [mul_le_mul_of_nonneg_left (E.bounds n).1 (sq_nonneg (n:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left (E.bounds n).2 (sq_nonneg (n:ℝ))]

end Evolution
end LinearRate.RankTwo
