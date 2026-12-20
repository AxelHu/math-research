import TwoIndicators.Paths

/-! Sharp equal-cost value for arbitrary positive prescribed weights. -/
noncomputable section
namespace TwoIndicators

variable {p q c d A B U : ℝ}

theorem balance (c d A B U : ℝ) :
    (2-c-d) * (c*A + d*B + U) =
      (1-d) * (A+U+(c+d-1)*B) + (1-c) * (B+U+(c+d-1)*A) := by
  ring

theorem equal_overlap (w : Arc p c d) (hp : 0 < p) (hu : 0 ≤ U) :
    mixture p c d A B U U = c*A + d*B + U := by
  rw [mixture, mul_comm c U, mul_comm d U, gauge_mul p hp hu w.1.le w.2.1.le,
    w.gauge_eq, mul_one]

theorem equal_cost_upper (hpq : p.HolderConjugate q) (w : Arc p c d)
    (f : Feasible q A B U U) :
    mixture p c d A B U U ≤ gauge p 1 (c+d-1) := by
  have hc := w.left_lt hpq.lt
  have hd := w.swap.left_lt hpq.lt
  have hk := sub_pos.mpr (w.sum_gt hpq.lt)
  have h₁ := two_holder_unit hpq zero_le_one hk.le
    (add_nonneg f.left f.first.le) f.right f.order₁
  have h₂ := two_holder_unit hpq hk.le zero_le_one
    f.left (add_nonneg f.right f.first.le) f.order₂
  rw [one_mul] at h₁
  rw [one_mul, gauge_comm] at h₂
  rw [equal_overlap w hpq.pos f.first.le]
  apply le_of_mul_le_mul_left _ (show 0 < 2-c-d by linarith)
  rw [balance]
  have a := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd.le)
  have b := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hc.le)
  linarith only [a,b]

theorem equal_cost_attains (hpq : p.HolderConjugate q) (w : Arc p c d) :
    ∃ A U : ℝ, Feasible q A A U U ∧
      (A+U)^q + A^q = 1 ∧ mixture p c d A A U U = gauge p 1 (c+d-1) := by
  let k := c+d-1
  have hk : 0 < k := sub_pos.mpr (w.sum_gt hpq.lt)
  have hk₁ : k < 1 := by
    dsimp [k]
    linarith [w.left_lt hpq.lt, w.swap.left_lt hpq.lt]
  have h := face_arc hpq zero_lt_one hk
  let a := face p k 1
  let b := face p 1 k
  have hlt : a < b := by
    have ht : a/b < 1 := by
      dsimp [a,b]
      rw [face_slope p zero_lt_one hk, div_one]
      exact Real.rpow_lt_one hk.le hk₁ hpq.sub_one_pos
    exact (div_lt_one h.1).mp ht
  have e : a + (b-a) = b := by ring
  have h₁ : (a+(b-a))^q + a^q = 1 := by rw [e]; exact h.2.2
  have h₂ : a^q + (a+(b-a))^q = 1 := by rw [add_comm]; exact h₁
  refine ⟨a,b-a,⟨h.2.1.le,h.2.1.le,sub_pos.mpr hlt,sub_pos.mpr hlt,
    h₁.le,h₂.le⟩,h₁,?_⟩
  rw [equal_overlap w hpq.pos (sub_nonneg.mpr hlt.le)]
  have key : 1*b + k*a = gauge p 1 k := face_support hpq zero_lt_one hk
  change c*a + d*a + (b-a) = gauge p 1 k
  rw [← key]
  dsimp [k]
  ring

/-- Exact least upper bound, including a feasible equality model. -/
theorem equal_cost_maximum (hpq : p.HolderConjugate q) (w : Arc p c d) :
    IsGreatest {v | ∃ A B U : ℝ, Feasible q A B U U ∧ v = (mixture p c d A B U U) ^ p}
      (1 + (c+d-1)^p) := by
  have hk := sub_pos.mpr (w.sum_gt hpq.lt)
  have eg : gauge p 1 (c+d-1) ^ p = 1 + (c+d-1)^p := by
    rw [gauge_pow hpq.pos zero_le_one hk.le, Real.one_rpow]
  constructor
  · obtain ⟨a,u,ha,_,he⟩ := equal_cost_attains hpq w
    exact ⟨a,a,u,ha,by rw [he, eg]⟩
  · rintro v ⟨a,b,u,hf,rfl⟩
    have hn : 0 ≤ mixture p c d a b u u := by
      rw [equal_overlap w hpq.pos hf.first.le]
      exact add_nonneg (add_nonneg (mul_nonneg w.1.le hf.left)
        (mul_nonneg w.2.1.le hf.right)) hf.first.le
    exact (Real.rpow_le_rpow hn (equal_cost_upper hpq w hf) hpq.nonneg).trans_eq eg

end TwoIndicators
