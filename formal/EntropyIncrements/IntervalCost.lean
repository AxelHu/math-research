import EntropyIncrements.Tent

/-!
# The scalar functions in the interval inequality

The derivative of the boundary cost is the rescaled level ky whose
enlargement has radius d. At the two endpoints it equals kb and zero.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace IntervalCost

def gain (h d : ℝ) := exp (h-2*d)

def level (h k d : ℝ) := (gain h d-k)/(gain h d-1)

def cost (h k d : ℝ) :=
  k*d + (k-1)/2 * (log (gain h d-1) - log (exp h-1))

@[simp] theorem gain_zero (h : ℝ) : gain h 0 = exp h := by
  simp [gain]

@[simp] theorem cost_zero (h k : ℝ) : cost h k 0 = 0 := by
  simp [cost]

theorem gain_gt {h d : ℝ} (hd : d < h/2) : 1 < gain h d :=
  Real.one_lt_exp_iff.mpr (by linarith only [hd])

theorem cost_deriv {h k d : ℝ} (hd : d < h/2) :
    HasDerivAt (cost h k) (level h k d) d := by
  have hz : 0 < exp (h-2*d)-1 := sub_pos.mpr (gain_gt hd)
  have h₁ := ((((((hasDerivAt_id' d).const_mul 2).const_sub h).exp).sub_const 1).log
    hz.ne').sub_const (log (exp h-1))
  have h₂ := ((hasDerivAt_id' d).const_mul k).fun_add (h₁.const_mul ((k-1)/2))
  convert h₂ using 1
  unfold level gain
  field_simp
  ring

/-- Coefficients for an input of height b, for an interval of length h. -/
structure Parameters (h b : ℝ) where
  k : ℝ
  D : ℝ
  hp : 0 < h
  bp : 0 < b
  bl : b < 1
  kg : 1 < k
  index : k * (1+(exp h-1)*b) = exp h
  Dp : 0 < D
  Dl : D < h/2
  edge : gain h D = k

variable {h b : ℝ}

theorem parameters (hh : 0 < h) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    Nonempty (Parameters h b) := by
  have ha := Real.one_lt_exp_iff.mpr hh
  have hx := sub_pos.mpr ha
  let c := 1+(exp h-1)*b
  have hc : 1 < c := lt_add_of_pos_right _ (mul_pos hx hb.1)
  have hc' : 0 < c := zero_lt_one.trans hc
  let k := exp h / c
  have hk : 1 < k := by
    apply (lt_div_iff₀ hc').mpr
    unfold c
    linarith only [mul_pos hx (sub_pos.mpr hb.2)]
  have he : k < exp h := (div_lt_iff₀ hc').mpr
    (lt_mul_of_one_lt_right (exp_pos h) hc)
  have hl : log k < h := (Real.log_lt_iff_lt_exp (zero_lt_one.trans hk)).mpr he
  refine ⟨⟨k,(h-log k)/2,hh,hb.1,hb.2,hk,div_mul_cancel₀ _ hc'.ne',?_,?_,?_⟩⟩
  · linarith only [hl]
  · linarith only [Real.log_pos hk]
  · unfold gain
    rw [show h-2*((h-log k)/2) = log k by ring,exp_log (zero_lt_one.trans hk)]

namespace Parameters

variable (P : Parameters h b)

theorem kp : 0 < P.k := zero_lt_one.trans P.kg

theorem kb : P.k * b < 1 := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr P.hp).le)
  linarith only [P.index,P.kg]

theorem right : P.k*(1-b) = exp h * (1-P.k*b) := by
  linarith only [P.index]

theorem level_zero : level h P.k 0 = P.k*b := by
  rw [level,gain_zero]
  apply (div_eq_iff (sub_pos.mpr (Real.one_lt_exp_iff.mpr P.hp)).ne').mpr
  linarith only [P.index]

theorem level_end : level h P.k P.D = 0 := by
  simp [level,P.edge]

theorem cost_end : 2 * cost h P.k P.D =
    P.k * log (1-b) - log (1-P.k*b) := by
  have hb := sub_pos.mpr P.bl
  have hc := sub_pos.mpr P.kb
  have ha := sub_pos.mpr (Real.one_lt_exp_iff.mpr P.hp)
  have e₁ := congrArg log P.right
  rw [log_mul P.kp.ne' hb.ne',log_mul (exp_pos h).ne' hc.ne',log_exp] at e₁
  have e₂ := congrArg log P.edge
  rw [gain,log_exp] at e₂
  have e₃ : P.k-1 = (exp h-1)*(1-P.k*b) := by linarith only [P.index]
  have e₄ := congrArg log e₃
  rw [log_mul ha.ne' hc.ne'] at e₄
  rw [cost,P.edge,e₄]
  linarith only [congrArg (fun y => P.k*y) e₁,congrArg (fun y => P.k*y) e₂]

end Parameters
end IntervalCost
end EntropyIncrements
