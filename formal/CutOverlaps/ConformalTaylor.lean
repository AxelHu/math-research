import CutOverlaps.ConformalDifferential

/-! The field of a finite pole is precisely twice the Euclidean inversion vector. The exact inversion metric gives a Lipschitz constant on arbitrary separated sets. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Lift
variable (F : Lift E) {p x y : E}

theorem gradient_zero (h : F.act none = none) (x : E) : F.gradient x = 0 := by
  have e : F.linear.symm (ray none) = (F.weight none)⁻¹ • ray none := by
    apply F.linear.injective
    rw [F.linear.apply_symm_apply,map_smul,F.action,h,inv_smul_smul₀ (F.pos _).ne']
  rw [gradient,e]
  simp [ray]

theorem gradient_pole (h : F.act (some p) = none) (g : F.den x ≠ 0) :
    F.gradient x = (2 / ‖p-x‖ ^ 2 : ℝ) • (p-x) := by
  have e : F.linear.symm (ray none) = (F.weight (some p))⁻¹ • ray (some p) := by
    apply F.linear.injective
    rw [F.linear.apply_symm_apply,map_smul,F.action,h,inv_smul_smul₀ (F.pos _).ne']
  rw [gradient,e,F.den_eq (F.finite g)]
  simp only [ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,←smul_sub,smul_smul,
    ←mul_inv,F.pole_weight h (F.finite g),dist_comm x p,dist_eq_norm,inv_div]

theorem gradient_size (h : F.act (some p) = none) (g : F.den x ≠ 0) :
    ‖F.gradient x‖ = 2 / dist p x := by
  have hx : p ≠ x := by rintro rfl; exact (F.den_nonzero.mp g) h
  rw [F.gradient_pole h g,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),dist_eq_norm]
  have ne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  field_simp

theorem gradient_variation (h : F.act (some p) = none) (g : F.den x ≠ 0) (k : F.den y ≠ 0) :
    dist (F.gradient x) (F.gradient y) = 2 / (dist p x * dist p y) * dist x y := by
  have hx : p ≠ x := by rintro rfl; exact (F.den_nonzero.mp g) h
  have hy : p ≠ y := by rintro rfl; exact (F.den_nonzero.mp k) h
  have e (u : E) : (2 / ‖u‖ ^ 2 : ℝ) • u = (2:ℝ) • ((1 / ‖u‖) ^ 2 • u) := by
    rw [smul_smul,div_pow,one_pow,mul_one_div]
  rw [F.gradient_pole h g,F.gradient_pole h k,e,e,dist_smul₀,
    dist_div_norm_sq_smul (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy),Real.norm_eq_abs,
    abs_of_pos zero_lt_two,dist_sub_left,one_pow,←dist_eq_norm,←dist_eq_norm]
  ring
end Lift

end CutOverlaps.Lorentz
end

/-! A global one-sided Taylor estimate, without integrating along segments. Using both orders and the inversion identity gives the two-sided estimate even on disconnected domains. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Lift
variable (F : Lift E) {p x y : E}
def height (x : E) := Real.log (F.scale (some x))

theorem scale_pole (h : F.act (some p) = none) (g : F.den x ≠ 0) (k : F.den y ≠ 0) :
    F.scale (some x) / F.scale (some y) = dist p y ^ 2 / dist p x ^ 2 := by
  rw [scale,scale,inv_div_inv,←mul_div_mul_right _ _ (F.pos (some p)).ne',
    F.pole_weight h (F.finite k),F.pole_weight h (F.finite g),dist_comm y p,dist_comm x p,
    div_div_div_cancel_right₀ two_ne_zero]

theorem geometric_pole (h : F.act (some p) = none) (g : F.den x ≠ 0) (k : F.den y ≠ 0) :
    F.scale (some x) / F.scale (some y) - 1 =
      ‖y-x‖^2 / (dist p x)^2 - ⟪F.gradient x,y-x⟫ := by
  have hx : dist p x ≠ 0 := dist_ne_zero.mpr (by rintro rfl; exact (F.den_nonzero.mp g) h)
  rw [F.scale_pole h g k,F.gradient_pole h g,real_inner_smul_left,←dist_eq_norm p x,
    dist_eq_norm p y,show p - y = p - x - (y - x) by abel,norm_sub_sq_real,←dist_eq_norm p x]
  field_simp
  ring

theorem log_gap (h : F.act (some p) = none) (g : F.den x ≠ 0) (k : F.den y ≠ 0) :
    F.height x - F.height y ≤ ‖y-x‖^2 / (dist p x)^2 - ⟪F.gradient x,y-x⟫ := by
  have a := F.scale_pos (some x)
  have b := F.scale_pos (some y)
  rw [←F.geometric_pole h g k,height,height,←Real.log_div a.ne' b.ne']
  exact Real.log_le_sub_one_of_pos (div_pos a b)

theorem zero_height (h : F.act none = none) (g : F.den x ≠ 0) (k : F.den y ≠ 0) :
    F.height x = F.height y := by
  rw [height,height,F.at_infty h (F.finite g),F.at_infty h (F.finite k)]
end Lift

end CutOverlaps.Lorentz
end

/-! Uniform estimates for arbitrary products. All errors are on the original core and use no convexity or enlargement. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

theorem inner_abs (u v : E) : |⟪u,v⟫| ≤ ‖u‖ * ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) u v

namespace Collar
variable {I U : Set E} (c : Collar I U) (F : Lift E) (h : F.forward U) {x y : E}

def stiff := 1 + 2/c.δ + 2/c.δ^2

omit [InnerProductSpace ℝ E] in
theorem stiff_pos : 0 < c.stiff := by
  have a := c.margin
  unfold stiff
  positivity

include c h

omit c in
theorem pole_out {p : E} (pole : F.act (some p) = none) : p ∉ U := by
  intro hp
  exact F.den_nonzero.mp (F.regular h hp) pole

theorem field_bound (hx : x ∈ I) : ‖F.gradient x‖ ≤ c.stiff := by
  obtain ⟨p,hp⟩ := F.act.surjective none
  cases p with
  | none => rw [F.gradient_zero hp,norm_zero]; exact c.stiff_pos.le
  | some p =>
    rw [F.gradient_size hp (F.regular h (c.sub hx))]
    have d := c.margin
    refine (div_le_div_of_nonneg_left zero_le_two d
      (c.far _ hx _ (pole_out F h hp))).trans ?_
    unfold stiff
    linarith only [show 0 ≤ 2 / c.δ ^ 2 by positivity]

theorem field_diff (hx : x ∈ I) (hy : y ∈ I) :
    ‖F.gradient y - F.gradient x‖ ≤ c.stiff * ‖y-x‖ := by
  obtain ⟨p,hp⟩ := F.act.surjective none
  cases p with
  | none =>
    rw [F.gradient_zero hp,F.gradient_zero hp,sub_self,norm_zero]
    exact mul_nonneg c.stiff_pos.le (norm_nonneg _)
  | some p =>
    rw [←dist_eq_norm,←dist_eq_norm,F.gradient_variation hp
      (F.regular h (c.sub hy)) (F.regular h (c.sub hx))]
    have d := c.margin
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    have o := pole_out F h hp
    have bd : c.δ ^ 2 ≤ dist p y * dist p x := by
      rw [sq]
      exact mul_le_mul (c.far _ hy _ o) (c.far _ hx _ o) d.le dist_nonneg
    refine (div_le_div_of_nonneg_left zero_le_two (pow_pos d 2) bd).trans ?_
    unfold stiff
    exact le_add_of_nonneg_left (by positivity)

theorem log_side (hx : x ∈ I) (hy : y ∈ I) :
    F.height x - F.height y + ⟪F.gradient x,y-x⟫ ≤ c.stiff * ‖y-x‖^2 := by
  have f := F.regular h (c.sub hx)
  have g := F.regular h (c.sub hy)
  obtain ⟨p,hp⟩ := F.act.surjective none
  cases p with
  | none =>
    rw [F.zero_height hp f g,sub_self,F.gradient_zero hp,inner_zero_left,zero_add]
    exact mul_nonneg c.stiff_pos.le (sq_nonneg _)
  | some p =>
    have b := F.log_gap hp f g
    rw [le_sub_iff_add_le] at b
    have d := c.margin
    have s := c.far _ hx _ (pole_out F h hp)
    refine b.trans ?_
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (one_div_le_one_div_of_le (pow_pos d 2)
      (pow_le_pow_left₀ d.le s 2) |>.trans ?_) |>.trans' (one_div _).symm.le
    unfold stiff
    exact (div_le_div_of_nonneg_right one_le_two (sq_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))

theorem log_taylor (hx : x ∈ I) (hy : y ∈ I) :
    |F.height y - F.height x - ⟪F.gradient x,y-x⟫| ≤ (2*c.stiff) * ‖y-x‖^2 := by
  have q := mul_nonneg c.stiff_pos.le (sq_nonneg ‖y-x‖)
  refine abs_le.mpr ⟨by linarith only [q,c.log_side F h hx hy],?_⟩
  have a := c.log_side F h hy hx
  rw [norm_sub_rev,←neg_sub y x,inner_neg_right] at a
  have b := (le_abs_self _).trans ((inner_abs (F.gradient y-F.gradient x) (y-x)).trans
    (mul_le_mul_of_nonneg_right (c.field_diff F h hx hy) (norm_nonneg _)))
  rw [inner_sub_left] at b
  linarith only [a,b]
end Collar

end CutOverlaps.Lorentz
end

/-! The skew part of the conformal generator and an elementary quadratic error bound. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

def spin (b v w : E) := ⟪b,w⟫ • v - ⟪v,w⟫ • b

theorem spin_map (O : E ≃ₗᵢ[ℝ] E) (b v w : E) :
    O (spin b v w) = spin (O b) (O v) (O w) := by
  simp only [spin,O.inner_map_map,map_sub,map_smul]

theorem spin_sub (a b v w : E) : spin (a-b) v w = spin a v w - spin b v w := by
  rw [spin,spin,spin,inner_sub_left,sub_smul,smul_sub]
  abel

theorem spin_diff (b v w z : E) : spin b v (w-z) = spin b v w - spin b v z := by
  rw [spin,spin,spin,inner_sub_right,inner_sub_right,sub_smul,sub_smul]
  abel

theorem spin_bound (b v w : E) : ‖spin b v w‖ ≤ 2 * ‖b‖ * ‖v‖ * ‖w‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right (inner_abs b w) (norm_nonneg v),
    mul_le_mul_of_nonneg_right (inner_abs v w) (norm_nonneg b)]

theorem spin_error (b c v w : E) {D : ℝ} (hb : ‖b‖ ≤ D) (hc : ‖c‖ ≤ D)
    (h : ‖c-b‖ ≤ D * ‖v‖) :
    ‖w - ⟪v,w⟫ • b + ⟪c,w⟫ • (v - (‖v‖^2/2 : ℝ) • b) - w - spin b v w‖ ≤
      (D+D^2/2) * ‖v‖^2 * ‖w‖ := by
  have nn := (norm_nonneg _).trans hb
  have e : w - ⟪v,w⟫ • b + ⟪c,w⟫ • (v - (‖v‖^2/2 : ℝ) • b) - w - spin b v w =
      ⟪c-b,w⟫ • v - (‖v‖^2/2 : ℝ) • (⟪c,w⟫ • b) := by
    rw [spin,inner_sub_left,sub_smul,smul_sub,smul_comm ⟪c,w⟫]
    abel
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖v‖^2/2)]
  have a : |⟪c-b,w⟫| ≤ D * ‖v‖ * ‖w‖ :=
    (inner_abs _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have k : |⟪c,w⟫| ≤ D * ‖w‖ :=
    (inner_abs _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg v),
    mul_le_mul_of_nonneg_left (mul_le_mul k hb (norm_nonneg _) (by positivity))
      (by positivity : 0 ≤ ‖v‖^2/2)]

end CutOverlaps.Lorentz
end

/-! Global distortion and first-order angular bounds on the original invariant set. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Collar
variable {I U : Set E} (c : Collar I U) (F : Lift E) (h : F.forward U) {x y : E}

def cost := 2*c.stiff + c.stiff^2/2
def speed := 2*c.stiff + c.cost*c.M

omit [InnerProductSpace ℝ E] in
theorem cost_pos : 0 < c.cost :=
  add_pos_of_pos_of_nonneg (mul_pos zero_lt_two c.stiff_pos) (by positivity)

omit [InnerProductSpace ℝ E] in
theorem speed_pos : 0 < c.speed :=
  add_pos (mul_pos zero_lt_two c.stiff_pos) (mul_pos c.cost_pos c.radius)

include c h

theorem height_control (hx : x ∈ I) (hy : y ∈ I) :
    |F.height y - F.height x - ⟪F.gradient x,y-x⟫| ≤ c.cost * ‖y-x‖ ^ 2 :=
  (c.log_taylor F h hx hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))

theorem height_lipschitz (hx : x ∈ I) (hy : y ∈ I) :
    |F.height y - F.height x| ≤ c.speed * ‖y-x‖ := by
  have a := c.height_control F h hx hy
  have b := (inner_abs (F.gradient x) (y-x)).trans
    (mul_le_mul_of_nonneg_right (c.field_bound F h hx) (norm_nonneg _))
  have r : ‖y-x‖ ≤ c.M := (dist_eq_norm y x).symm.trans_le (c.length y hy x hx)
  have m := mul_le_mul_of_nonneg_left r
    (mul_nonneg c.cost_pos.le (norm_nonneg (y-x)))
  unfold speed
  linarith only [a,b,m,mul_nonneg c.stiff_pos.le (norm_nonneg (y-x)),
    abs_sub_abs_le_abs_sub (F.height y-F.height x) ⟪F.gradient x,y-x⟫]

variable [FiniteDimensional ℝ E]

theorem orth_taylor (hx : x ∈ I) (hy : y ∈ I) (w : E) :
    ‖F.orth y w - F.orth x w - F.orth x (spin (F.gradient x) (y-x) w)‖ ≤
      c.cost * ‖y-x‖^2 * ‖w‖ := by
  rw [F.orth_increment (F.regular h (c.sub hx)) (F.regular h (c.sub hy)),←map_sub,
    ←map_sub,LinearIsometryEquiv.norm_map]
  refine (spin_error _ _ _ _ (c.field_bound F h hx) (c.field_bound F h hy)
    (c.field_diff F h hx hy)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add_left (by linarith only [c.stiff_pos] : c.stiff ≤ 2*c.stiff) _)
    (sq_nonneg _)) (norm_nonneg _)

theorem orth_lipschitz (hx : x ∈ I) (hy : y ∈ I) (w : E) :
    ‖F.orth y w - F.orth x w‖ ≤ c.speed * ‖y-x‖ * ‖w‖ := by
  have a := c.orth_taylor F h hx hy w
  have b := spin_bound (F.gradient x) (y-x) w
  have r : ‖y-x‖ ≤ c.M := (dist_eq_norm y x).symm.trans_le (c.length y hy x hx)
  have m := mul_le_mul_of_nonneg_left r
    (mul_nonneg (mul_nonneg c.cost_pos.le (norm_nonneg (y-x))) (norm_nonneg w))
  have t := norm_sub_norm_le (F.orth y w - F.orth x w)
    (F.orth x (spin (F.gradient x) (y-x) w))
  rw [LinearIsometryEquiv.norm_map] at t
  unfold speed
  linarith only [a,b,m,t,mul_le_mul_of_nonneg_right (c.field_bound F h hx)
    (mul_nonneg (norm_nonneg (y-x)) (norm_nonneg w))]
end Collar

end CutOverlaps.Lorentz
end

/-! Recenter the test at its noiseless basepoint by right translation. Its orthogonal drift is bounded uniformly, with no dependence on the sizes of either derivative. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Motion
theorem inverse (U V : Motion E) : dist U⁻¹ V⁻¹ = dist U V := by
  rw [←left U⁻¹ V⁻¹ U,←right _ _ V,mul_inv_cancel,mul_assoc,inv_mul_cancel,mul_one,one_mul,
    dist_comm]

theorem composition (U V Y Z : Motion E) :
    dist (U*V) (Y*Z) ≤ dist U Y + dist V Z := by
  simpa only [right,left] using dist_triangle (U*V) (Y*V) (Y*Z)

theorem rotor_component (U V : Motion E) : dist U.2 V.2 ≤ dist U V := by
  rw [group_dist]
  exact le_max_right ..

theorem real_component (U V : Motion E) : |U.1.toAdd - V.1.toAdd| ≤ dist U V := by
  rw [group_dist]
  exact le_max_left ..

theorem scalar_inv (u : Multiplicative ℝ) : u⁻¹.toAdd = -u.toAdd := rfl

end Motion

open Motion
variable [FiniteDimensional ℝ E]

namespace Lift
variable (F G : Lift E)

def offset (x : E) := F.motion x * (G.motion x)⁻¹

def nudge (x y : E) := F.offset G y * (F.offset G x)⁻¹

theorem nudge_scalar (x y : E) :
    (F.nudge G x y).1.toAdd = F.height y - F.height x - (G.height y - G.height x) := by
  rw [nudge,offset,offset]
  change F.height y + -G.height y + -(F.height x + -G.height x) = _
  abel

theorem nudge_rotor (x y w : E) :
    (F.nudge G x y).2 (F.orth x w) = F.orth y ((G.orth y).symm ((G.orth x) w)) := by
  rw [nudge,offset,offset,_root_.mul_inv_rev,inv_inv]
  change F.orth y ((G.orth y).symm (G.orth x ((F.orth x).symm (F.orth x w)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
end Lift

namespace Collar
variable {I U : Set E} (c : Collar I U) (F G : Lift E) (h : F.forward U) (k : G.forward U)
variable {x y : E}

include c h

theorem motion_lipschitz (hx : x ∈ I) (hy : y ∈ I) :
    dist (F.motion y) (F.motion x) ≤ c.speed * ‖y-x‖ := by
  rw [group_dist]
  exact max_le (c.height_lipschitz F h hx hy)
    (rotor_le (mul_nonneg c.speed_pos.le (norm_nonneg _)) (c.orth_lipschitz F h hx hy))

include k
theorem offset_lipschitz (hx : x ∈ I) (hy : y ∈ I) :
    dist (F.offset G y) (F.offset G x) ≤ 2 * c.speed * ‖y-x‖ := by
  refine (composition ..).trans ?_
  rw [inverse,mul_assoc,two_mul]
  exact add_le_add (c.motion_lipschitz F h hx hy) (c.motion_lipschitz G k hx hy)

theorem nudge_bound (hx : x ∈ I) (hy : y ∈ I) :
    dist (F.nudge G x y) 1 ≤ 2 * c.speed * ‖y-x‖ := by
  rw [Lift.nudge,←Motion.right _ _ (F.offset G x),one_mul,mul_assoc,inv_mul_cancel,mul_one]
  exact c.offset_lipschitz F G h k hx hy

theorem scalar_taylor (hx : x ∈ I) (hy : y ∈ I) :
    |(F.nudge G x y).1.toAdd - ⟪F.gradient x - G.gradient x,y-x⟫| ≤ 2*c.cost * ‖y-x‖^2 := by
  rw [F.nudge_scalar,inner_sub_left,sub_sub_sub_comm,mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add (c.height_control F h hx hy) (c.height_control G k hx hy))

end Collar

end CutOverlaps.Lorentz
end

/-! First-order expansion of the recentered noncommutative derivative ratio. The input vector is acted on by the inverse moving frame of G. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open Motion
namespace Collar
variable {I U : Set E} (c : Collar I U) (F G : Lift E) (h : F.forward U) (k : G.forward U)
variable {x y : E}

def curvature := 2*c.cost + 4*c.stiff*c.speed

omit [InnerProductSpace ℝ E] in
theorem curvature_low : 2*c.cost ≤ c.curvature :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) c.stiff_pos.le) c.speed_pos.le)

omit [InnerProductSpace ℝ E] in
theorem curvature_pos : 0 < c.curvature :=
  (mul_pos zero_lt_two c.cost_pos).trans_le c.curvature_low

variable [FiniteDimensional ℝ E]
include c h k

omit [FiniteDimensional ℝ E] in
theorem spin_gap (hx : x ∈ I) :
    ‖F.gradient x - G.gradient x‖ ≤ 2*c.stiff := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (c.field_bound F h hx) (c.field_bound G k hx))

theorem rotor_gap (hx : x ∈ I) (hy : y ∈ I) (z : E) :
    ‖F.orth y z - F.orth x ((G.orth x).symm (G.orth y z)) -
      F.orth x (spin (F.gradient x - G.gradient x) (y-x) z)‖ ≤ 2*c.cost*‖y-x‖^2*‖z‖ := by
  let a := F.orth y z - F.orth x z - F.orth x (spin (F.gradient x) (y-x) z)
  let b := G.orth y z - G.orth x z - G.orth x (spin (G.gradient x) (y-x) z)
  have bd := norm_sub_le a (F.orth x ((G.orth x).symm b))
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at bd
  have e := bd.trans (add_le_add (c.orth_taylor F h hx hy z) (c.orth_taylor G k hx hy z))
  rw [←two_mul,←mul_assoc,←mul_assoc] at e
  convert e using 2
  dsimp only [a,b]
  rw [spin_sub,map_sub,map_sub (G.orth x).symm,map_sub (G.orth x).symm,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    map_sub,map_sub (F.orth x)]
  abel

theorem ratio_rotor (hx : x ∈ I) (hy : y ∈ I) (w : E) :
    ‖(F.nudge G x y).2 (F.orth x w) - F.orth x w -
      F.orth x (spin (F.gradient x - G.gradient x) (y-x) w)‖ ≤
      c.curvature * ‖y-x‖^2 * ‖w‖ := by
  let z := (G.orth y).symm (G.orth x w)
  have a : G.orth y z = G.orth x w := LinearIsometryEquiv.apply_symm_apply _ _
  have b : ‖z‖ = ‖w‖ := by simp [z]
  have d := c.orth_lipschitz G k hx hy z
  rw [a,←map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev w z,b] at d
  have q := c.rotor_gap F G h k hx hy z
  rw [a,LinearIsometryEquiv.symm_apply_apply,b] at q
  have l := (spin_bound (F.gradient x-G.gradient x) (y-x) (z-w)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (c.spin_gap F G h k hx) zero_le_two) (norm_nonneg _)) d
      (norm_nonneg _) (by have := c.stiff_pos; positivity))
  rw [spin_diff] at l
  let m := fun u => F.orth x (spin (F.gradient x - G.gradient x) (y-x) u)
  have t := norm_sub_le (F.orth y z-F.orth x w-m z) (m w-m z)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (m w)] at t
  dsimp only [m] at t
  rw [←map_sub,LinearIsometryEquiv.norm_map] at t
  rw [F.nudge_rotor]
  exact t.trans ((add_le_add q l).trans_eq (by unfold curvature; ring))

theorem rotor_taylor (hx : x ∈ I) (hy : y ∈ I) (w : E) :
    ‖(F.nudge G x y).2 w - w -
      spin (F.orth x (F.gradient x-G.gradient x)) (F.orth x (y-x)) w‖ ≤
      c.curvature * ‖y-x‖^2 * ‖w‖ := by
  obtain ⟨v,rfl⟩ := (F.orth x).surjective w
  rw [←spin_map,LinearIsometryEquiv.norm_map]
  exact c.ratio_rotor F G h k hx hy v

end Collar

end CutOverlaps.Lorentz
end
