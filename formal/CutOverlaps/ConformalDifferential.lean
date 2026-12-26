import CutOverlaps.ConformalTransversality
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Uniform derivative-ratio frames directly from fixed length
escape. There is no need to compactify the set of limit poles or to
pad individual witnesses by distinct left extensions. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

variable [FiniteDimensional ℝ E] [Finite A] [Nonempty A]

theorem detecting.fields {n : ℕ} (d : detecting f n) (q : Core Ω f) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Lift E, P.forward q.I → ∀ x ∈ q.I, ∀ v : E, ∀ b : ℝ,
      ∃ w : List A, w.length = n ∧ c * ‖v‖ ≤ |b - (P * product f w).field x v| := by
  obtain ⟨a,ha,low⟩ := d.uniform
  obtain ⟨C,hC,high⟩ := upper_pairs f n q.I q.compact
  refine ⟨a / (2*C),by positivity,?_⟩
  intro P hP x hx v b
  by_cases ne : v = 0
  · exact ⟨List.replicate n (Classical.arbitrary A),List.length_replicate,
      by rw [ne,norm_zero,mul_zero]; exact abs_nonneg _⟩
  let z := tangent x v + b • ray (some x)
  have vv : ‖v‖ ≤ 2*‖z‖ := tangent_lower x v b
  have nz : z ≠ 0 := fun t => (norm_pos_iff.mpr ne).not_ge (by simpa [t] using vv)
  obtain ⟨w,l,bw⟩ := low P.row z P.row_unit nz
  have den := (P * product f w).regular (P.forward_mul hP (product_forward f q.acts w)) hx
  dsimp only [z] at bw
  rw [P.row_factor _ den,abs_mul] at bw
  have h := bw.trans (mul_le_mul_of_nonneg_right (high w l x hx _ P.row_unit) (abs_nonneg _))
  refine ⟨w,l,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*C)]
  linarith only [mul_le_mul_of_nonneg_left vv ha.le,h]

theorem Core.derivative_frame (q : Core Ω f) (ho : o ∈ Ω)
    (span : hull (range (point f o)) = ⊤)
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) :
    ∃ N, ∀ n ≥ N, 2 ∣ n → ∃ c : ℝ, 0 < c ∧
      ∀ P : Lift E, P.forward q.I → ∀ x ∈ q.I, ∀ v : E, ∀ base : List A,
      ∃ w : List A, w.length = n ∧ c * ‖v‖ ≤
        |((P * product f base).field x - (P * product f w).field x) v| := by
  obtain ⟨N,d⟩ := q.detecting ho span moves
  refine ⟨N,?_⟩
  intro n hn en
  obtain ⟨c,hc,t⟩ := (d n hn en).fields q
  exact ⟨c,hc,fun P hP x hx v base => t P hP x hx v ((P * product f base).field x v)⟩

end CutOverlaps.Lorentz
end

/-! The logarithmic gradient is the horizontal part of the backward
null line in the moving frame of x. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Lift
variable (F : Lift E)

def gradient (x : E) : E :=
  (F.den x)⁻¹ • ((F.linear.symm (ray none)).1 - (F.linear.symm (ray none)).2.1 • x)

theorem back_pair (z : Space E) :
    pair (F.linear.symm (ray none)) z = -(F.linear z).2.1 := by
  rw [←F.preserves,F.linear.apply_symm_apply]
  simp [pair,ray]

theorem gradient_field [FiniteDimensional ℝ E] (x v : E) :
    ⟪F.gradient x,v⟫ = F.field x v := by
  rw [gradient,real_inner_smul_left,inner_sub_left,real_inner_smul_left,field_apply]
  have e := F.back_pair (tangent x v)
  simp only [pair,tangent_apply,mul_zero,sub_zero] at e
  rw [e,mul_neg,neg_mul]
  rfl

theorem backward_split {x : E} (nz : F.den x ≠ 0) :
    F.linear.symm (ray none) = (F.linear.symm (ray none)).2.1 • ray (some x) +
      F.den x • (tangent x (F.gradient x) + ray none) := by
  let S := F.linear.symm (ray none)
  have b : ⟪x,S.1⟫ - S.2.1 * (‖x‖^2/2) - S.2.2 = -F.den x := by
    rw [real_inner_comm]
    simpa only [pair,ray,mul_one] using F.back_pair (ray (some x))
  change S = S.2.1 • ray (some x) + F.den x •
    (tangent x ((F.den x)⁻¹ • (S.1 - S.2.1 • x)) + ray none)
  simp only [tangent_apply,ray,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,mul_zero,
    add_zero,smul_inv_smul₀ nz,real_inner_smul_right,inner_sub_right,
    real_inner_self_eq_norm_sq]
  apply Prod.ext
  · exact (add_sub_cancel ..).symm
  apply Prod.ext
  · rfl
  dsimp only
  field_simp
  linarith only [b]
end Lift

end CutOverlaps.Lorentz
end

/-! Differentiating the homogeneous lift before dividing by the
denominator. The two null directions give the linear and quadratic
terms of a finite coordinate chart. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open Filter Topology

def screen (y : E) : Space E →ₗ[ℝ] E :=
  LinearMap.fst ℝ E (ℝ × ℝ) -
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ E (ℝ × ℝ))).smulRight y

theorem screen_apply (y : E) (z : Space E) : screen y z = z.1 - z.2.1 • y := rfl

theorem screen_self (y : E) : screen y (ray (some y)) = 0 := by
  simp [screen_apply,ray]

theorem screen_none (y : E) : screen y (ray none) = 0 := by simp [screen_apply,ray]

namespace Lift
variable (F : Lift E) [FiniteDimensional ℝ E]

def jac (x : E) := fderiv ℝ F.value x

theorem jac_deriv {x : E} (nz : F.den x ≠ 0) : HasFDerivAt F.value (F.jac x) x :=
  (F.value_smooth nz).hasFDerivAt

omit [FiniteDimensional ℝ E] in
theorem horizontal {x : E} (nz : F.den x ≠ 0) :
    F.den x • F.value x = (F.linear (ray (some x))).1 :=
  smul_inv_smul₀ nz _

theorem jac_screen {x : E} (nz : F.den x ≠ 0) (v : E) :
    F.den x • F.jac x v = screen (F.value x) (F.linear (tangent x v)) := by
  have d := (F.linear.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp x
    (tangent_deriv x)).fst
  have e : F.den • F.value =ᶠ[𝓝 x] (fun y => (F.linear (ray (some y))).1) := by
    filter_upwards [(F.den_smooth x).continuousAt.eventually_ne nz] with y hy
    exact F.horizontal hy
  have eq := ((F.den_deriv x).smul (F.jac_deriv nz)).unique (d.congr_of_eventuallyEq e)
  rw [screen_apply,eq_sub_iff_add_eq]
  exact DFunLike.congr_fun eq v

theorem jac_apply {x : E} (nz : F.den x ≠ 0) (v : E) :
    F.jac x v = (F.den x)⁻¹ • screen (F.value x) (F.linear (tangent x v)) := by
  rw [←F.jac_screen nz,inv_smul_smul₀ nz]

theorem screen_vertical {x : E} (nz : F.den x ≠ 0) :
    screen (F.value x) (F.linear (ray none)) = -(F.den x • F.jac x (F.gradient x)) := by
  have e := congrArg (fun z => screen (F.value x) (F.linear z)) (F.backward_split nz)
  dsimp only at e
  simp only [F.linear.apply_symm_apply,screen_none,map_add,map_smul,F.action (some x),F.finite nz,
    screen_self,smul_zero,zero_add,←F.jac_screen nz] at e
  have h := (smul_eq_zero.mp e.symm).resolve_left nz
  exact eq_neg_of_add_eq_zero_right h

end Lift

end CutOverlaps.Lorentz
end

/-! Smooth Jacobian, products and two-sided local inverse at every
finite point of a global Möbius transformation. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open Filter Topology
namespace Lift
variable (F G : Lift E) [FiniteDimensional ℝ E]

theorem value_C {x : E} (nz : F.den x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n F.value x := by
  have r : ContDiffAt ℝ n (fun y => ray (some y)) x := by
    exact contDiffAt_id.prodMk (contDiffAt_const.prodMk ((contDiffAt_id.norm_sq ℝ).div_const 2))
  have k := F.linear.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp x r
  exact (k.snd.fst.inv nz).smul k.fst

theorem jac_smooth {x : E} (nz : F.den x ≠ 0) : DifferentiableAt ℝ F.jac x :=
  ((F.value_C nz 2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem product_jac {x : E} (g : G.den x ≠ 0) (h : F.den (G.value x) ≠ 0) :
    (F*G).jac x = (F.jac (G.value x)).comp (G.jac x) := by
  have t : (F*G).value =ᶠ[𝓝 x] F.value ∘ G.value := by
    filter_upwards [(G.den_smooth _).continuousAt.eventually_ne g,
      ((F.den_smooth _).continuousAt.comp (G.value_smooth g).continuousAt).eventually_ne h] with y gy fy
    apply (F*G).value_eq
    rw [act_mul,G.finite gy,F.finite fy]
    rfl
  exact t.fderiv_eq.trans (fderiv_comp _ (F.value_smooth h) (G.value_smooth g))

omit [FiniteDimensional ℝ E] in
theorem inv_act {x : E} (nz : F.den x ≠ 0) : (F⁻¹).act (some (F.value x)) = some x :=
  F.act.symm_apply_eq.mpr (F.finite nz).symm

omit [FiniteDimensional ℝ E] in
theorem inv_finite {x : E} (nz : F.den x ≠ 0) : (F⁻¹).den (F.value x) ≠ 0 :=
  (F⁻¹).den_nonzero.mpr (by rw [F.inv_act nz]; simp)

omit [FiniteDimensional ℝ E] in
theorem jac_one (x : E) : (1 : Lift E).jac x = ContinuousLinearMap.id ℝ E := by
  have e : (1 : Lift E).value = id := funext fun _ => (1 : Lift E).value_eq rfl
  rw [jac,e,fderiv_id]

theorem jac_cancel {x : E} (nz : F.den x ≠ 0) (w : E) :
    (F⁻¹).jac (F.value x) (F.jac x w) = w := by
  rw [←ContinuousLinearMap.comp_apply,←product_jac _ _ nz (F.inv_finite nz),
    inv_mul_cancel,jac_one,ContinuousLinearMap.id_apply]

theorem jac_surj {x : E} (nz : F.den x ≠ 0) : Function.Surjective (F.jac x) :=
  LinearMap.injective_iff_surjective.mp (show Function.Injective (F.jac x).toLinearMap from
    Function.LeftInverse.injective (show Function.LeftInverse ((F⁻¹).jac (F.value x))
      (F.jac x).toLinearMap from F.jac_cancel nz))
end Lift

end CutOverlaps.Lorentz
end

/-! The scale-rotation group and the derivative cocycle. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

abbrev Motion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Multiplicative ℝ × (E ≃ₗᵢ[ℝ] E)

namespace Lift
variable (F G : Lift E) [FiniteDimensional ℝ E]

def orth (x : E) : E ≃ₗᵢ[ℝ] E :=
  if nz : F.den x ≠ 0 then
    LinearIsometry.toLinearIsometryEquiv
      { toLinearMap := (F.scale (some x))⁻¹ • (F.jac x).toLinearMap
        norm_map' := fun v => by
          change ‖(F.scale (some x))⁻¹ • F.jac x v‖ = ‖v‖
          rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (F.scale_pos _),
            jac,F.derivative nz,inv_mul_cancel_left₀ (F.scale_pos _).ne'] } rfl
  else 1

theorem orth_apply {x : E} (nz : F.den x ≠ 0) (v : E) :
    F.orth x v = (F.scale (some x))⁻¹ • F.jac x v := by
  rw [orth,dif_pos nz]
  rfl

theorem jac_orth {x : E} (nz : F.den x ≠ 0) (v : E) :
    F.jac x v = F.scale (some x) • F.orth x v := by
  rw [F.orth_apply nz,smul_inv_smul₀ (F.scale_pos _).ne']

omit [FiniteDimensional ℝ E] in
theorem product_den {x : E} (g : G.den x ≠ 0) (h : F.den (G.value x) ≠ 0) :
    (F*G).den x ≠ 0 :=
  (F*G).den_nonzero.mpr (by rw [act_mul,G.finite g,F.finite h]; simp)

theorem product_orth {x : E} (g : G.den x ≠ 0) (h : F.den (G.value x) ≠ 0) :
    (F*G).orth x = F.orth (G.value x) * G.orth x := by
  ext v
  change _ = F.orth (G.value x) (G.orth x v)
  rw [(F*G).orth_apply (F.product_den G g h),scale_mul,G.finite g,product_jac _ _ g h,
    ContinuousLinearMap.comp_apply,G.jac_orth g,map_smul,F.jac_orth h,smul_smul (G.scale _),mul_comm (G.scale _),
    inv_smul_smul₀ (mul_ne_zero (F.scale_pos _).ne' (G.scale_pos _).ne')]

def motion (x : E) : Motion E :=
  (Multiplicative.ofAdd (Real.log (F.scale (some x))),F.orth x)

theorem product_motion {x : E} (g : G.den x ≠ 0) (h : F.den (G.value x) ≠ 0) :
    (F*G).motion x = F.motion (G.value x) * G.motion x := by
  rw [motion,F.product_orth G g h,scale_mul,G.finite g,
    Real.log_mul (F.scale_pos _).ne' (G.scale_pos _).ne']
  rfl

theorem orth_one (x : E) : (1 : Lift E).orth x = 1 := by
  ext v
  rw [orth_apply _ ((1 : Lift E).den_nonzero.mpr (Option.some_ne_none x)),jac_one]
  change (1 : ℝ)⁻¹⁻¹ • v = v
  simp

theorem motion_one (x : E) : (1 : Lift E).motion x = 1 := by
  rw [motion,orth_one]
  change (Multiplicative.ofAdd (Real.log (1 : ℝ)⁻¹), (1 : E ≃ₗᵢ[ℝ] E)) = 1
  rw [inv_one,Real.log_one]
  rfl
end Lift

end CutOverlaps.Lorentz
end

/-! Coordinates of logarithmic velocities. Every coordinate unit vector is one of the rank-one test velocities. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

abbrev Axes (ι : Type*) [LinearOrder ι] :=
  Option {p : ι × ι // p.1 < p.2}

def sketch (e : OrthonormalBasis ι ℝ E) (b v : E) : Axes ι → ℝ
  | none => ⟪b,v⟫
  | some p => ⟪v,e p.val.1⟫ * ⟪b,e p.val.2⟫ - ⟪b,e p.val.1⟫ * ⟪v,e p.val.2⟫

def vary (e : OrthonormalBasis ι ℝ E) (v : E) : E →ₗ[ℝ] (Axes ι → ℝ) where
  toFun := fun b => sketch e b v
  map_add' := by
    intro x y
    funext p
    cases p <;> simp [sketch,inner_add_left]
    ring
  map_smul' := by
    intro a x
    funext p
    cases p <;> simp [sketch,real_inner_smul_left]
    ring

def push (e : OrthonormalBasis ι ℝ E) (b : E) : E →ₗ[ℝ] (Axes ι → ℝ) where
  toFun := sketch e b
  map_add' := by
    intro x y
    funext p
    cases p <;> simp [sketch,inner_add_left,inner_add_right]
    ring
  map_smul' := by
    intro a x
    funext p
    cases p <;> simp [sketch,real_inner_smul_left,real_inner_smul_right]
    ring

theorem sketch_self (e : OrthonormalBasis ι ℝ E) (i : ι) :
    sketch e (e i) (e i) = Pi.single none 1 := by
  funext p
  cases p with
  | none => simp [sketch,e.norm_eq_one]
  | some p => simp [sketch]

theorem sketch_pair (e : OrthonormalBasis ι ℝ E) {i j : ι} (h : i < j) :
    sketch e (e j) (e i) = Pi.single (some ⟨(i,j),h⟩) 1 := by
  have on := orthonormal_iff_ite.mp e.orthonormal
  funext p
  cases p with
  | none => simp [sketch,on,h.ne']
  | some p =>
    obtain ⟨⟨k,l⟩,hk⟩ := p
    change k < l at hk
    simp only [sketch,on,Pi.single_apply,Option.some.injEq,Subtype.mk.injEq,Prod.mk.injEq]
    split_ifs <;> first | ring1 | grind

theorem sketch_basis [Nonempty ι] (e : OrthonormalBasis ι ℝ E) (p : Axes ι) :
    ∃ b v : E, ‖b‖ = 1 ∧ ‖v‖ = 1 ∧ sketch e b v = Pi.single p 1 := by
  cases p with
  | none =>
    let i := Classical.arbitrary ι
    exact ⟨e i,e i,e.norm_eq_one _,e.norm_eq_one _,sketch_self e _⟩
  | some p =>
    exact ⟨e p.val.2,e p.val.1,e.norm_eq_one _,e.norm_eq_one _,sketch_pair e p.property⟩

end Motion

end CutOverlaps.Lorentz
end

/-! The bi-invariant operator metric on the similarity group. Its scope is local to Motion. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Motion
abbrev Rotor (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] := V ≃ₗᵢ[ℝ] V

def mat (U : Rotor E) := U.toLinearIsometry.toContinuousLinearMap

theorem mat_inj : Function.Injective (mat (E := E)) := by
  intro U V h
  ext x
  exact DFunLike.congr_fun h x

scoped instance : MetricSpace (Rotor E) := MetricSpace.induced mat mat_inj inferInstance

theorem rotor_dist (U V : Rotor E) : dist U V = ‖mat U - mat V‖ := dist_eq_norm (mat U) (mat V)

theorem rotor_le {U V : Rotor E} {a : ℝ} (ha : 0 ≤ a)
    (test : ∀ x : E, ‖U x - V x‖ ≤ a * ‖x‖) : dist U V ≤ a := by
  rw [rotor_dist]
  exact (mat U - mat V).opNorm_le_bound ha test

theorem rotor_apply (U V : Rotor E) (v : E) : ‖U v - V v‖ ≤ dist U V * ‖v‖ := by
  rw [rotor_dist]
  exact (mat U - mat V).le_opNorm v

theorem rotor_mul (U V : Rotor E) (x : E) : (U * V) x = U (V x) := rfl

theorem rotor_left (U V W : Rotor E) : dist (W*U) (W*V) = dist U V := by
  apply le_antisymm
  · apply rotor_le dist_nonneg
    intro v
    rw [rotor_mul,rotor_mul,←map_sub,W.norm_map]
    exact rotor_apply U V v
  apply rotor_le dist_nonneg
  intro v
  rw [←W.norm_map (U v - V v),map_sub]
  exact rotor_apply (W*U) (W*V) v

theorem rotor_right (U V W : Rotor E) : dist (U*W) (V*W) = dist U V := by
  apply le_antisymm
  · apply rotor_le dist_nonneg
    intro v
    simpa only [rotor_mul,W.norm_map] using rotor_apply U V (W v)
  apply rotor_le dist_nonneg
  intro v
  simpa only [rotor_mul,W.apply_symm_apply,W.symm.norm_map] using rotor_apply (U*W) (V*W) (W.symm v)

theorem group_dist (U V : Motion E) :
    dist U V = max |U.1.toAdd - V.1.toAdd| (dist U.2 V.2) := by
  rw [Prod.dist_eq]
  exact congrArg (fun r => max r (dist U.2 V.2)) (Real.dist_eq _ _)

theorem scalar_mul (u v : Multiplicative ℝ) : (u*v).toAdd = u.toAdd + v.toAdd := rfl

theorem left (U V W : Motion E) : dist (W*U) (W*V) = dist U V := by
  rw [group_dist,group_dist,Prod.fst_mul,Prod.fst_mul,Prod.snd_mul,Prod.snd_mul,rotor_left,
    scalar_mul,scalar_mul,add_sub_add_left_eq_sub]

theorem right (U V W : Motion E) : dist (U*W) (V*W) = dist U V := by
  rw [group_dist,group_dist,Prod.fst_mul,Prod.fst_mul,Prod.snd_mul,Prod.snd_mul,rotor_right,
    scalar_mul,scalar_mul,add_sub_add_right_eq_sub]
end Motion

end CutOverlaps.Lorentz
end

/-! Exact displacement and normalized angular increment between arbitrary finite points. The correction involves only the two endpoint gradients. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

theorem ray_step (x y : E) :
    ray (some y) = ray (some x) + tangent x (y-x) + (‖y-x‖^2/2 : ℝ) • ray none := by
  simp only [ray,tangent_apply,Prod.mk_add_mk,Prod.smul_mk,smul_zero,smul_eq_mul,
    mul_zero,mul_one,add_zero,add_sub_cancel,Prod.mk.injEq,inner_sub_right,norm_sub_sq_real,
    real_inner_self_eq_norm_sq,real_inner_comm x y]
  exact ⟨trivial,trivial,by ring⟩

theorem tangent_step (x y w : E) :
    tangent y w = tangent x w + ⟪y-x,w⟫ • ray none := by
  simp [tangent_apply,ray,inner_sub_left]

theorem screen_step (x y : E) (z : Space E) :
    screen y z = screen x z - z.2.1 • (y-x) := by
  simp only [screen_apply,smul_sub]
  abel

namespace Lift
variable (F : Lift E) [FiniteDimensional ℝ E] {x y : E}

theorem orth_screen (hx : F.den x ≠ 0) (w : E) :
    F.orth x w = screen (F.value x) (F.linear (tangent x w)) := by
  rw [F.orth_apply hx,scale,inv_inv,←F.den_eq (F.finite hx),F.jac_screen hx]

theorem orth_vertical (hx : F.den x ≠ 0) :
    screen (F.value x) (F.linear (ray none)) = -(F.orth x (F.gradient x)) := by
  rw [F.screen_vertical hx,F.orth_screen hx,F.jac_screen hx]

theorem displacement (hx : F.den x ≠ 0) (hy : F.den y ≠ 0) :
    F.den y • (F.value y - F.value x) =
      F.orth x ((y-x) - (‖y-x‖^2/2 : ℝ) • F.gradient x) := by
  have e : F.den y • (F.value y - F.value x) =
      screen (F.value x) (F.linear (ray (some y))) := by
    rw [screen_apply,smul_sub,F.horizontal hy]
    rfl
  rw [e,ray_step x y,map_add,map_add,map_smul,map_add,map_add,map_smul,F.action (some x),
    F.finite hx,map_smul,screen_self,smul_zero,zero_add,F.orth_vertical hx,←F.orth_screen hx]
  simp only [map_sub,map_smul,smul_neg]
  abel

theorem tangent_den (hx : F.den x ≠ 0) (w : E) :
    (F.linear (tangent x w)).2.1 = -(F.den x * ⟪F.gradient x,w⟫) := by
  rw [F.gradient_field,field_apply,neg_mul,mul_neg,neg_neg,mul_inv_cancel_left₀ hx]

theorem orth_increment (hx : F.den x ≠ 0) (hy : F.den y ≠ 0) (w : E) :
    F.orth y w = F.orth x (w - ⟪y-x,w⟫ • F.gradient x +
      ⟪F.gradient y,w⟫ • ((y-x) - (‖y-x‖^2/2 : ℝ) • F.gradient x)) := by
  rw [F.orth_screen hy,screen_step (F.value x) _,F.tangent_den hy,neg_smul,
    sub_neg_eq_add,mul_comm (F.den y),←smul_smul,F.displacement hx hy,tangent_step x y,
    map_add,map_smul,map_add,map_smul,←F.orth_screen hx,F.orth_vertical hx,smul_neg]
  simp only [map_add,map_sub,map_smul]
  abel
end Lift

end CutOverlaps.Lorentz
end

/-! A frame bound directly in dual coordinates. The conjugating orthogonal map is arbitrary, so fixed factors in the product may be included. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

variable [FiniteDimensional ℝ E]

theorem linear_as_inner (L : E →ₗ[ℝ] ℝ) : ∃ u : E, ∀ x, L x = ⟪u,x⟫ := by
  letI := FiniteDimensional.complete ℝ E
  exact ⟨(InnerProductSpace.toDual ℝ E).symm L.toContinuousLinearMap,
    fun x => (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x) (y := L.toContinuousLinearMap)).symm⟩

omit [FiniteDimensional ℝ E] in
theorem linear_bound {u : E} (L : E →ₗ[ℝ] ℝ) (hu : ∀ x, L x = ⟪u,x⟫)
    {v : E} (hv : ‖v‖ = 1) : |L v| ≤ ‖u‖ := by
  rw [hu]
  simpa only [Real.norm_eq_abs,hv,mul_one] using norm_inner_le_norm (𝕜 := ℝ) u v

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
variable [Finite A] [Nonempty A]

open Motion

def axis (j : Motion.Axes ι) : Motion.Axes ι → ℝ := Pi.single j 1

theorem probe (e : OrthonormalBasis ι ℝ E) (L : (Motion.Axes ι → ℝ) →ₗ[ℝ] ℝ)
    (j : Motion.Axes ι) (O : E ≃ₗᵢ[ℝ] E) : ∃ u v : E, ‖v‖ = 1 ∧ |L (axis j)| ≤ ‖u‖ ∧
    ∀ a, L (sketch e (O a) v) = ⟪u,a⟫ := by
  obtain ⟨b,v,hb,hv,basis⟩ := sketch_basis e j
  let M := L.comp ((vary e v).comp O.toLinearEquiv.toLinearMap)
  obtain ⟨u,hu⟩ := linear_as_inner M
  have test (a : E) : L (sketch e (O a) v) = ⟪u,a⟫ := hu a
  have low : |L (axis j)| ≤ ‖u‖ := by
    rw [axis,←basis,←O.apply_symm_apply b]
    change |M (O.symm b)| ≤ ‖u‖
    exact linear_bound M hu (v := O.symm b) (by rw [O.symm.norm_map,hb])
  exact ⟨u,v,hv,low,test⟩

theorem Core.frame_direction (q : Core Ω f) (ho : o ∈ Ω)
    (span : hull (range (point f o)) = ⊤)
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) :
    ∃ N, ∀ n ≥ N, 2 ∣ n → ∃ c : ℝ, 0 < c ∧
      ∀ P : Lift E, P.forward q.I → ∀ x ∈ q.I, ∀ base : List A,
      ∀ (O : E ≃ₗᵢ[ℝ] E) (e : OrthonormalBasis ι ℝ E)
        (L : (Motion.Axes ι → ℝ) →ₗ[ℝ] ℝ) (j : Motion.Axes ι),
      ∃ (w : List A) (v : E), w.length = n ∧ ‖v‖ = 1 ∧ c * |L (axis j)| ≤
        |L (sketch e (O ((P * product f base).gradient x - (P * product f w).gradient x))
          (O v))| := by
  obtain ⟨N,d⟩ := q.derivative_frame ho span moves
  refine ⟨N,?_⟩
  intro n hn en
  obtain ⟨c,hc,t⟩ := d n hn en
  refine ⟨c,hc,?_⟩
  intro P hP x hx base O e L j
  obtain ⟨u,v,hv,low,test⟩ := probe e L j O
  obtain ⟨w,l,bw⟩ := t P hP x hx u base
  refine ⟨w,O.symm v,l,by rw [O.symm.norm_map,hv],?_⟩
  rw [O.apply_symm_apply,test,real_inner_comm,inner_sub_left,
    Lift.gradient_field,Lift.gradient_field]
  rw [ContinuousLinearMap.sub_apply] at bw
  exact (mul_le_mul_of_nonneg_left low hc.le).trans bw

end CutOverlaps.Lorentz
end

/-! A single independent selector and a single continuation suffice for a quantitative dual test. The stopping word, base point, orthogonal action and dual test may all be chosen after seeing the environment. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}
variable [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
variable [Finite A] [Nonempty A]

open Motion

theorem Core.interrogate (q : Core Ω f) (ho : o ∈ Ω)
    (span : hull (range (point f o)) = ⊤)
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) :
    ∃ N, ∀ n ≥ N, 2 ∣ n → ∃ c : ℝ, 0 < c ∧
      ∀ P : Lift E, P.forward q.I → ∀ x ∈ q.I, ∀ base B : List A, ∀ y ∈ q.I, ∀ z ∈ q.I,
      ∀ (O : E ≃ₗᵢ[ℝ] E) (e : OrthonormalBasis ι ℝ E)
        (L : (Motion.Axes ι → ℝ) →ₗ[ℝ] ℝ) (j : Motion.Axes ι),
      ∃ w t : List A, w.length = n ∧ t.length = n ∧
        c * |L (axis j)| * (product f B).scale (some z) ≤
        |L (sketch e (O ((P * product f base).gradient x - (P * product f w).gradient x))
          (O ((product f (B ++ t)).value y - x)))| := by
  obtain ⟨N,d⟩ := q.detecting ho span moves
  obtain ⟨M,h⟩ := q.frame_direction (ι := ι) ho span moves
  refine ⟨max N M,?_⟩
  intro n hn en
  obtain ⟨a,ha,r⟩ := (d n (le_trans (le_max_left ..) hn) en).reference q
  obtain ⟨c,hc,s⟩ := h n (le_trans (le_max_right ..) hn) en
  refine ⟨a*c,by positivity,?_⟩
  intro P hP x hx base B y hy z hz O e L j
  obtain ⟨w,v,len,hv,low⟩ := s P hP x hx base O e L j
  let b := O ((P * product f base).gradient x - (P * product f w).gradient x)
  let F := L.comp ((push e b).comp O.toLinearEquiv.toLinearMap)
  obtain ⟨u,hu⟩ := linear_as_inner F
  have bd : c * |L (axis j)| ≤ ‖u‖ := low.trans (linear_bound F hu hv)
  obtain ⟨t,lt,edge⟩ := r B x u y hy z hz
  have ev (a : E) : L (sketch e b (O a)) = ⟪u,a⟫ := hu a
  refine ⟨w,t,len,lt,?_⟩
  rw [product_append,ev,mul_assoc a c]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bd ha.le)
    ((product f B).scale_pos _).le) edge

end CutOverlaps.Lorentz
end
