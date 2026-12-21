import IrregularPins.SharpProfiles.Definitions

/-! Exact slope and stopping depth of the capped extremizer. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


def steep (h q : ℝ) := q / alpha h
def stop (h q t : ℝ) := firstTerm h q t / q
def ramp (m t x : ℝ) := min (m*x) t

variable {d h q t m v x y : ℝ}

/-- Auxiliary consequences of the low-slope regime. -/
structure Bend (d h q t m v : ℝ) : Prop where
  params : Parameters d h q t
  slope : alpha h*m = q
  lower : t ≤ m
  upper : m ≤ q+1
  left : 0 ≤ v
  right : v ≤ 1
  target : q*v = firstTerm h q t
  balance : t + m - q = (2*m-q)*v

theorem bend_params (P : Parameters d h q t) (hl : alpha h*t ≤ q) :
    Bend d h q t (steep h q) (stop h q t) := by
  let m := steep h q
  let v := stop h q t
  have hs : alpha h*m = q := mul_div_cancel₀ _ P.alpha_pos.ne'
  have hm : (h-1)*m = q*h := by
    have he := congrArg (fun a : ℝ => a*h) hs
    change alpha h*m*h = q*h at he
    rw [alpha,div_mul_eq_mul_div,div_mul_cancel₀ _ P.hpos.ne'] at he
    exact he
  have hv : q*v = firstTerm h q t := mul_div_cancel₀ _ P.pos.ne'
  have hp : 0 < h-1 := by linarith [P.two]
  have hh : 0 < h+1 := by linarith [P.two]
  have he : q*v*(h+1) = (h-1)*t+q := by
    rw [hv,firstTerm,div_mul_cancel₀ _ hh.ne']
  have ht : t ≤ m := le_of_mul_le_mul_left (hl.trans_eq hs.symm) P.alpha_pos
  have hu : m ≤ q+1 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hm,P.quota]
  have ht₀ := P.pos.trans_le P.floor
  have hv₀ : 0 ≤ v := by
    apply le_of_mul_le_mul_left _ P.pos
    rw [hv,mul_zero,firstTerm]
    exact (div_pos (add_pos (mul_pos hp ht₀) P.pos) hh).le
  have hv₁ : v ≤ 1 := by
    apply le_of_mul_le_mul_left _ P.pos
    rw [hv,mul_one,firstTerm,div_le_iff₀ hh]
    linarith only [hm,mul_le_mul_of_nonneg_left ht hp.le]
  refine ⟨P,hs,ht,hu,hv₀,hv₁,hv,?_⟩
  apply mul_left_cancel₀ hp.ne'
  linarith only [hm,congrArg (fun r : ℝ => r*v) hm,he]

theorem Bend.mq (W : Bend d h q t m v) : q ≤ m := W.params.floor.trans W.lower

theorem Bend.positive (W : Bend d h q t m v) : 0 < m := W.params.pos.trans_le W.mq

theorem Bend.high (W : Bend d h q t m v) : t ≤ m*v := by
  linarith only [W.balance,mul_nonneg (sub_nonneg.mpr W.mq) (sub_nonneg.mpr W.right)]

theorem Bend.flat (W : Bend d h q t m v) (hx : v ≤ x) : ramp m t x = t :=
  min_eq_right (W.high.trans (mul_le_mul_of_nonneg_left hx W.positive.le))

theorem Bend.capped (W : Bend d h q t m v) (hxy : x ≤ y) :
    ramp m t y - ramp m t x ≤ m*(y-x) := by
  unfold ramp
  rcases le_total (m*x) t with h|h
  · rw [min_eq_left h]
    linarith only [min_le_left (m*y) t]
  · rw [min_eq_right h]
    linarith only [min_le_right (m*y) t,mul_nonneg W.positive.le (sub_nonneg.mpr hxy)]

theorem Bend.profile (W : Bend d h q t m v) : Profile d t (ramp m t) where
  zero := by
    unfold ramp
    rw [mul_zero,min_eq_left (W.params.pos.le.trans W.params.floor)]
  floor := fun _ hx => le_min (mul_le_mul_of_nonneg_right W.lower hx.1)
    (mul_le_of_le_one_right (W.params.pos.le.trans W.params.floor) hx.2)
  mono := fun _ _ _ _ hxy => min_le_min (mul_le_mul_of_nonneg_left hxy W.positive.le) le_rfl
  slope := by
    intro x y _ hxy _
    exact (W.capped hxy).trans (mul_le_mul_of_nonneg_right
      (show m ≤ d by linarith [W.upper,W.params.quota,W.params.dim]) (sub_nonneg.mpr hxy))

end SharpProfiles
