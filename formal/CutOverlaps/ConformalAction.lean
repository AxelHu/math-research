import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Null coordinates for the one-point compactification, including
the point at infinity. Distinct positive rays have strictly negative
pairing, also in dimensions one and two. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Space (E : Type*) := E × ℝ × ℝ

def pair (u v : Space E) : ℝ :=
  ⟪u.1,v.1⟫ - u.2.1 * v.2.2 - u.2.2 * v.2.1

def ray : Option E → Space E
  | some x => (x,1,‖x‖^2/2)
  | none => (0,0,1)

theorem pair_comm (u v : Space E) : pair u v = pair v u := by
  rw [pair,pair,real_inner_comm]
  ring

theorem pair_add (u v w : Space E) : pair (u+v) w = pair u w + pair v w := by
  simp only [pair,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

theorem pair_smul (a b : ℝ) (u v : Space E) :
    pair (a • u) (b • v) = a * b * pair u v := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem pair_finite (x y : E) :
    pair (ray (some x)) (ray (some y)) = -(dist x y)^2/2 := by
  simp only [pair,ray,dist_eq_norm,norm_sub_sq_real]
  ring

theorem pair_infty (x : E) : pair (ray (some x)) (ray none) = -1 := by
  simp [pair,ray]

theorem null (x : Option E) : pair (ray x) (ray x) = 0 := by
  cases x with
  | none => simp [pair,ray]
  | some x => simp [pair_finite]

theorem negative {x y : Option E} (ne : x ≠ y) : pair (ray x) (ray y) < 0 := by
  cases x <;> cases y
  · exact (ne rfl).elim
  · rw [pair_comm,pair_infty]; norm_num
  · rw [pair_infty]; norm_num
  · rw [pair_finite]
    have pos := dist_pos.mpr (mt (congrArg some) ne)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos pos 2)) (by norm_num)

theorem ray_injective {x y : Option E} {a b : ℝ} (ha : 0 < a)
    (eq : a • ray x = b • ray y) : x = y ∧ a = b := by
  have same : x = y := by
    by_contra ne
    have h := congrArg (fun v => pair v ((1:ℝ) • ray y)) eq
    dsimp only at h
    rw [pair_smul,pair_smul,null,mul_zero,mul_one] at h
    exact (mul_neg_of_pos_of_neg ha (negative ne)).ne h
  subst y
  refine ⟨rfl,?_⟩
  cases x with
  | none => simpa [ray] using congrArg (fun v => v.2.2) eq
  | some x => simpa [ray] using congrArg (fun v => v.2.1) eq

def hull (K : Set E) : Submodule ℝ (Space E) := Submodule.span ℝ ((ray ∘ some) '' K)

def sphere (V : Submodule ℝ (Space E)) : Set (Option E) := {x | ray x ∈ V}

theorem sphere_minimal {K : Set E} {V : Submodule ℝ (Space E)} :
    hull K ≤ V ↔ ∀ x ∈ K, some x ∈ sphere V := by
  rw [hull,Submodule.span_le,image_subset_iff]
  rfl

theorem in_hull {K : Set E} {x : E} (hx : x ∈ K) : ray (some x) ∈ hull K :=
  sphere_minimal.mp le_rfl x hx

end CutOverlaps.Lorentz
end

/-! Linear lifts preserving the Lorentz form and the future rays.
The multiplication convention is the same as in the product entropy
library: the leftmost map acts last. Both orientations are allowed. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Lift (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  linear : Space E ≃ₗ[ℝ] Space E
  preserves : ∀ u v, pair (linear u) (linear v) = pair u v
  act : Equiv.Perm (Option E)
  weight : Option E → ℝ
  pos : ∀ x, 0 < weight x
  action : ∀ x, linear (ray x) = weight x • ray (act x)

namespace Lift

variable (F G : Lift E)

@[ext]
theorem ext (eq : ∀ x, F.linear x = G.linear x) : F = G := by
  have hL : F.linear = G.linear := LinearEquiv.ext eq
  have he (x) : F.act x = G.act x ∧ F.weight x = G.weight x :=
    ray_injective (F.pos x) ((F.action x).symm.trans ((eq _).trans (G.action x)))
  have ha : F.act = G.act := Equiv.ext (fun x => (he x).1)
  have hw : F.weight = G.weight := funext (fun x => (he x).2)
  cases F
  cases G
  congr

instance : One (Lift E) := ⟨{
  linear := LinearEquiv.refl _ _
  preserves := fun _ _ => rfl
  act := Equiv.refl _
  weight := fun _ => 1
  pos := fun _ => one_pos
  action := fun _ => (one_smul ℝ _).symm
}⟩

instance : Mul (Lift E) := ⟨fun F G => {
  linear := G.linear.trans F.linear
  preserves := fun u v => (F.preserves _ _).trans (G.preserves u v)
  act := G.act.trans F.act
  weight := fun x => G.weight x * F.weight (G.act x)
  pos := fun x => mul_pos (G.pos _) (F.pos _)
  action := by
    intro x
    change F.linear (G.linear (ray x)) = _
    rw [G.action,map_smul,F.action,mul_smul]
    rfl
}⟩

instance : Inv (Lift E) := ⟨fun F => {
  linear := F.linear.symm
  preserves := by
    intro u v
    simpa only [LinearEquiv.apply_symm_apply] using
      (F.preserves (F.linear.symm u) (F.linear.symm v)).symm
  act := F.act.symm
  weight := fun x => (F.weight (F.act.symm x))⁻¹
  pos := fun _ => inv_pos.mpr (F.pos _)
  action := by
    intro x
    apply F.linear.injective
    rw [LinearEquiv.apply_symm_apply,map_smul,F.action,Equiv.apply_symm_apply,
      inv_smul_smul₀ (F.pos _).ne']
}⟩

instance : Group (Lift E) where
  one_mul _ := ext _ _ fun _ => rfl
  mul_one _ := ext _ _ fun _ => rfl
  mul_assoc _ _ _ := ext _ _ fun _ => rfl
  inv_mul_cancel F := ext _ _ F.linear.symm_apply_apply

theorem linear_mul (u : Space E) : (F*G).linear u = F.linear (G.linear u) := rfl
theorem act_mul (x : Option E) : (F*G).act x = F.act (G.act x) := rfl
theorem weight_mul (x : Option E) :
    (F*G).weight x = G.weight x * F.weight (G.act x) := rfl

def scale (x : Option E) := (F.weight x)⁻¹

theorem scale_pos (x : Option E) : 0 < F.scale x := inv_pos.mpr (F.pos _)

theorem scale_mul (x : Option E) :
    (F*G).scale x = F.scale (G.act x) * G.scale x := by
  rw [scale,weight_mul,mul_inv_rev]
  rfl

theorem rays (x y : Option E) :
    F.weight x * F.weight y * pair (ray (F.act x)) (ray (F.act y)) = pair (ray x) (ray y) := by
  rw [←pair_smul,←F.action,←F.action,F.preserves]

theorem distance {x y x' y' : E} (hx : F.act (some x) = some x') (hy : F.act (some y) = some y') :
    dist x' y' ^ 2 = F.scale (some x) * F.scale (some y) * dist x y ^ 2 := by
  have h := F.rays (some x) (some y)
  rw [hx,hy,pair_finite,pair_finite] at h
  rw [scale,scale,←mul_inv,←div_eq_inv_mul,eq_div_iff (mul_pos (F.pos _) (F.pos _)).ne']
  linear_combination -2 * h

end Lift

end CutOverlaps.Lorentz
end

/-! The remaining elementary Möbius generators. Orthogonal maps
need not preserve orientation, and a positive dilation has reciprocal
weights at the two distinguished null axes. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def orthogonal (U : E ≃ₗᵢ[ℝ] E) : Lift E where
  linear := U.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (ℝ × ℝ))
  preserves := by
    intro u v
    change pair (U u.1,u.2) (U v.1,v.2) = _
    rw [pair,pair,U.inner_map_map]
  act := Equiv.optionCongr U.toEquiv
  weight := fun _ => 1
  pos := fun _ => one_pos
  action := by
    intro x
    rw [one_smul]
    cases x with
    | none =>
      change (U 0,(0:ℝ),1) = ((0:E),0,1)
      rw [map_zero]
    | some x =>
      change (U x,(1:ℝ),‖x‖^2/2) = (U x,1,‖U x‖^2/2)
      rw [U.norm_map]

def stretchLinear (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) :
    Space E →ₗ[ℝ] Space E where
  toFun v := (v.1,v.2.1/r,r*v.2.2)
  map_add' := by
    intro x y
    ext <;> simp [mul_add,add_div]
  map_smul' := by
    intro a x
    ext <;> simp <;> ring

theorem stretch_inv {r : ℝ} (nz : r ≠ 0) (v : Space E) :
    stretchLinear E r⁻¹ (stretchLinear E r v) = v := by
  ext <;> simp [stretchLinear,div_mul_cancel₀ _ nz,
    inv_mul_cancel_left₀ nz]

def dilation (r : ℝ) (pos : 0 < r) : Lift E where
  linear := LinearEquiv.ofLinear (stretchLinear E r) (stretchLinear E r⁻¹)
    (LinearMap.ext (by
      intro x
      simpa only [inv_inv] using stretch_inv (inv_ne_zero pos.ne') x))
    (LinearMap.ext (stretch_inv pos.ne'))
  preserves := by
    intro u v
    change pair (stretchLinear E r u) (stretchLinear E r v) = _
    simp only [stretchLinear,LinearMap.coe_mk,AddHom.coe_mk,pair]
    field_simp
  act := Equiv.optionCongr (LinearEquiv.smulOfNeZero ℝ E r pos.ne').toEquiv
  weight := fun x => if x.isSome then r⁻¹ else r
  pos := fun x => by split <;> positivity
  action := by
    intro x
    cases x with
    | none =>
      change stretchLinear E r (ray none) = r • ray none
      ext <;> simp [stretchLinear,ray]
    | some x =>
      change stretchLinear E r (ray (some x)) = r⁻¹ • ray (some (r • x))
      ext <;> simp [stretchLinear,ray,norm_smul,Real.norm_of_nonneg pos.le,
        inv_smul_smul₀ pos.ne']
      field_simp

end CutOverlaps.Lorentz
end

/-! Unit inversion has a linear lift interchanging the two null axes.
Its scale is exactly the reciprocal squared distance to the pole. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Classical

def flipLinear : Space E →ₗ[ℝ] Space E where
  toFun v := (v.1,2*v.2.2,v.2.1/2)
  map_add' := by
    intro x y
    ext <;> simp [mul_add,add_div]
  map_smul' := by
    intro a x
    ext <;> simp <;> ring

theorem flip_twice (v : Space E) : flipLinear (flipLinear v) = v := by
  simp only [flipLinear,LinearMap.coe_mk,AddHom.coe_mk]
  exact Prod.ext rfl (Prod.ext (by ring) (by ring))

def reciprocal (x : E) := (‖x‖^2)⁻¹ • x

theorem reciprocal_square {x : E} (ne : x ≠ 0) : ‖reciprocal x‖^2 = (‖x‖^2)⁻¹ := by
  have N := norm_ne_zero_iff.mpr ne
  rw [reciprocal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  field_simp

theorem reciprocal_ne {x : E} (ne : x ≠ 0) : reciprocal x ≠ 0 :=
  smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))) ne

def flipPoint : Option E → Option E
  | none => some 0
  | some x => if x = 0 then none else some (reciprocal x)

theorem flip_involutive : Function.Involutive (flipPoint (E := E)) := by
  rintro (_|x)
  · simp [flipPoint]
  by_cases ne : x = 0
  · simp [flipPoint,ne]
  have val : reciprocal (reciprocal x) = x := by
    change (‖reciprocal x‖^2)⁻¹ • reciprocal x = x
    rw [reciprocal_square ne,inv_inv,reciprocal,
      smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))]
  rw [flipPoint,if_neg ne,flipPoint,if_neg (reciprocal_ne ne),val]

def flipWeight : Option E → ℝ
  | none => 2
  | some x => if x = 0 then 1/2 else ‖x‖^2

def inversion : Lift E where
  linear := LinearEquiv.ofLinear flipLinear flipLinear
    (LinearMap.ext flip_twice) (LinearMap.ext flip_twice)
  preserves := by
    intro u v
    change pair (flipLinear u) (flipLinear v) = _
    simp only [flipLinear,LinearMap.coe_mk,AddHom.coe_mk,pair]
    ring
  act := flip_involutive.toPerm
  weight := flipWeight
  pos := by
    rintro (_|x)
    · norm_num [flipWeight]
    rw [flipWeight]
    split
    · norm_num
    next ne => exact pow_pos (norm_pos_iff.mpr ne) _
  action := by
    intro x
    change flipLinear (ray x) = flipWeight x • ray (flipPoint x)
    cases x with
    | none => ext <;> norm_num [flipLinear,flipPoint,flipWeight,ray]
    | some x =>
      by_cases ne : x = 0
      · subst x
        ext <;> norm_num [flipLinear,flipPoint,flipWeight,ray]
      rw [flipPoint,if_neg ne,flipWeight,if_neg ne]
      have n := norm_ne_zero_iff.mpr ne
      ext <;> simp [flipLinear,ray,reciprocal_square ne]
      · exact (smul_inv_smul₀ (pow_ne_zero 2 n) x).symm
      all_goals field_simp

theorem inversion_some {x : E} (ne : x ≠ 0) :
    inversion.act (some x) = some (reciprocal x) := by
  change flipPoint (some x) = some (reciprocal x)
  rw [flipPoint,if_neg ne]

theorem inversion_zero : inversion.act (some (0:E)) = none := by
  change flipPoint (some (0:E)) = none
  simp [flipPoint]

theorem inversion_none : (inversion (E := E)).act none = some 0 := rfl

end CutOverlaps.Lorentz
end

/-! Away from the pole a lift is a differentiable rational map.
Its positive two-point scale is precisely the operator norm of the
Fréchet derivative. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter Topology
namespace Lift
variable (F : Lift E)

def den (x : E) := (F.linear (ray (some x))).2.1

def value (x : E) := (F.den x)⁻¹ • (F.linear (ray (some x))).1

theorem den_eq {x y : E} (xy : F.act (some x) = some y) :
    F.den x = F.weight (some x) := by
  rw [den,F.action,xy]
  simp [ray]

theorem value_eq {x y : E} (xy : F.act (some x) = some y) : F.value x = y := by
  rw [value,F.den_eq xy,F.action,xy]
  exact inv_smul_smul₀ (F.pos _).ne' _

theorem finite {x : E} (nz : F.den x ≠ 0) : F.act (some x) = some (F.value x) := by
  cases h : F.act (some x) with
  | some y => rw [F.value_eq h]
  | none => exact (nz (by rw [den,F.action,h]; simp [ray])).elim

theorem den_nonzero {x : E} :
    F.den x ≠ 0 ↔ F.act (some x) ≠ none := by
  refine ⟨fun h => by rw [F.finite h]; simp,?_⟩
  intro h
  cases eq : F.act (some x) with
  | some y => rw [F.den_eq eq]; exact (F.pos _).ne'
  | none => exact (h eq).elim

variable [FiniteDimensional ℝ E]

theorem smooth (x : E) :
    DifferentiableAt ℝ (fun z => F.linear (ray (some z))) x := by
  have h : DifferentiableAt ℝ (fun z : E => ray (some z)) x := by
    have h₀ : DifferentiableAt ℝ (fun t : E => t) x := differentiableAt_id
    have sq : DifferentiableAt ℝ (fun z : E => ‖z‖^2) x := DifferentiableAt.norm_sq ℝ h₀
    have half : DifferentiableAt ℝ (fun z : E => ‖z‖^2/2) x := by
      simp only [div_eq_mul_inv]
      exact sq.mul (differentiableAt_const _)
    exact h₀.prodMk ((differentiableAt_const (1:ℝ)).prodMk half)
  exact F.linear.toContinuousLinearEquiv.differentiableAt.comp x h

theorem den_smooth (x : E) : DifferentiableAt ℝ F.den x :=
  (F.smooth x).snd.fst

theorem value_smooth {x : E} (nz : F.den x ≠ 0) : DifferentiableAt ℝ F.value x :=
  ((F.den_smooth x).inv nz).smul (F.smooth x).fst

theorem scale_cont {x : E} (nz : F.den x ≠ 0) :
    ContinuousAt (fun y => F.scale (some y)) x := by
  apply ((F.den_smooth x).continuousAt.inv₀ nz).congr
  filter_upwards [(F.den_smooth x).continuousAt.eventually_ne nz] with y hy
  exact congrArg Inv.inv (F.den_eq (F.finite hy))

theorem derivative {x : E} (nz : F.den x ≠ 0) (v : E) :
    ‖fderiv ℝ F.value x v‖ = F.scale (some x) * ‖v‖ := by
  have line := ((F.value_smooth nz).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  have tends : Tendsto (fun t : ℝ => x+t • v) (𝓝[≠] 0) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    simpa only [zero_smul,add_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have sc := F.scale_cont nz |>.tendsto.comp tends
  have lim := (sc.mul_const (F.scale (some x))).mul_const (‖v‖^2)
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (F.scale_pos _).le (norm_nonneg _))).mp
  rw [mul_pow,pow_two (F.scale (some x))]
  apply tendsto_nhds_unique (line.norm.pow 2)
  refine lim.congr' ?_
  filter_upwards [tends.eventually ((F.den_smooth x).continuousAt.eventually_ne nz),
    self_mem_nhdsWithin] with t ht nt
  have ne : t ≠ 0 := nt
  have eq := F.distance (F.finite ht) (F.finite nz)
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul] at eq
  dsimp only [Function.comp_apply]
  rw [norm_smul,norm_inv,mul_pow,eq,mul_pow]
  have pos := norm_ne_zero_iff.mpr ne
  field_simp

theorem derivative_norm [Nontrivial E] {x : E} (nz : F.den x ≠ 0) :
    ‖fderiv ℝ F.value x‖ = F.scale (some x) := by
  apply ContinuousLinearMap.opNorm_eq_of_bounds (F.scale_pos _).le
    (fun v => (F.derivative nz v).le)
  intro N _ bound
  obtain ⟨v,ne⟩ := exists_ne (0:E)
  exact le_of_mul_le_mul_right ((F.derivative nz v).symm.trans_le (bound v))
    (norm_pos_iff.mpr ne)

end Lift

end CutOverlaps.Lorentz
end

/-! Three rays resolve the projective scalar ambiguity. Equality on
any set of at least three finite points determines both the linear
lift on its span and all scales there. The argument applies without a
common word length and without a separation assumption. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set E}

/-- Two distinct witnesses different from any prescribed member. -/
def Rich (K : Set E) : Prop :=
  K.Nonempty ∧ ∀ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, x ≠ y ∧ x ≠ z ∧ y ≠ z

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem rich_infinite (infinite : K.Infinite) : Rich K := by
  refine ⟨infinite.nonempty,?_⟩
  intro x _
  obtain ⟨y,hy,ny⟩ := infinite.exists_notMem_finite (finite_singleton x)
  obtain ⟨z,hz,nz⟩ := infinite.exists_notMem_finite ((finite_singleton x).insert y)
  rw [mem_singleton_iff] at ny
  rw [mem_insert_iff,mem_singleton_iff,not_or] at nz
  exact ⟨y,hy,z,hz,Ne.symm ny,Ne.symm nz.2,Ne.symm nz.1⟩

namespace Lift
variable (F G : Lift E)
    (same : ∀ x ∈ K, F.act (some x) = G.act (some x))

include same in
theorem weights_pair {x y : E} (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) :
    F.weight (some x) * F.weight (some y) = G.weight (some x) * G.weight (some y) := by
  have sep : G.act (some x) ≠ G.act (some y) :=
    G.act.injective.ne (fun eq => ne (Option.some.inj eq))
  apply mul_right_cancel₀ (negative sep).ne
  rw [←same x hx,←same y hy,F.rays,same x hx,same y hy,G.rays]

include same in
theorem weights (rich : Rich K) {x : E} (hx : x ∈ K) :
    F.weight (some x) = G.weight (some x) := by
  obtain ⟨y,hy,z,hz,xy,xz,yz⟩ := rich.2 x hx
  have hxy := F.weights_pair G same hx hy xy
  have hxz := F.weights_pair G same hx hz xz
  have hyz := F.weights_pair G same hy hz yz
  have sq : F.weight (some x)^2 = G.weight (some x)^2 := by
    apply mul_right_cancel₀ (mul_pos (G.pos (some y)) (G.pos (some z))).ne'
    calc
      _ = (F.weight (some x) * F.weight (some y)) *
          (F.weight (some x) * F.weight (some z)) := by rw [←hyz]; ring
      _ = _ := by rw [hxy,hxz]; ring
  exact (sq_eq_sq₀ (F.pos _).le (G.pos _).le).mp sq

include same in
theorem on_hull (rich : Rich K) : EqOn F.linear G.linear (hull K : Set (Space E)) := by
  intro u hu
  change u ∈ Submodule.span ℝ ((ray ∘ some) '' K) at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,hx,rfl⟩ := hu
    simp only [Function.comp_apply,F.action,G.action,F.weights G same rich hx,same x hx]
  | zero => simp only [map_zero]
  | add u v _ _ hu hv => rw [map_add,map_add,hu,hv]
  | smul a u _ hu => rw [map_smul,map_smul,hu]

theorem hull_data (eq : EqOn F.linear G.linear (hull K : Set (Space E)))
    {x : Option E} (hx : x ∈ sphere (hull K)) :
    F.act x = G.act x ∧ F.scale x = G.scale x := by
  have h := ray_injective (F.pos x) ((F.action x).symm.trans ((eq hx).trans (G.action x)))
  exact ⟨h.1,congrArg Inv.inv h.2⟩

theorem restriction_iff (rich : Rich K) :
    (∀ x ∈ K, F.act (some x) = G.act (some x)) ↔
      EqOn F.act G.act (sphere (hull K)) := by
  refine ⟨fun h _ hx => (F.hull_data G (F.on_hull G h rich) hx).1,?_⟩
  exact fun h _ hx => h (in_hull hx)

theorem lift_iff (rich : Rich K) :
    EqOn F.act G.act (sphere (hull K)) ↔
      EqOn F.linear G.linear (hull K : Set (Space E)) :=
  ⟨fun eq => F.on_hull G ((F.restriction_iff G rich).mpr eq) rich,
    fun eq _ hx => (F.hull_data G eq hx).1⟩

theorem scale_eq (rich : Rich K) (eq : EqOn F.act G.act (sphere (hull K))) :
    EqOn F.scale G.scale (sphere (hull K)) :=
  fun _ hx => (F.hull_data G ((F.lift_iff G rich).mp eq) hx).2

end Lift

end CutOverlaps.Lorentz
end

/-! Translation on the compactification and its future-preserving
lift. The multiplier at infinity is also exactly one. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shiftLinear (t : E) : Space E →ₗ[ℝ] Space E where
  toFun v :=
    (v.1 + v.2.1 • t, v.2.1, v.2.2 + ⟪t,v.1⟫ + v.2.1 * (‖t‖^2 / 2))
  map_add' := by
    intro x y
    ext <;> simp [inner_add_right,add_smul,add_add_add_comm]
    ring
  map_smul' := by
    intro a x
    ext <;> simp [real_inner_smul_right,smul_add,smul_smul]
    ring

theorem shift_neg (t : E) (v : Space E) :
    shiftLinear (-t) (shiftLinear t v) = v := by
  simp only [shiftLinear,LinearMap.coe_mk,AddHom.coe_mk,inner_neg_left,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_neg,smul_neg,
    add_neg_cancel_right]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

def translation (t : E) : Lift E where
  linear := LinearEquiv.ofLinear (shiftLinear t) (shiftLinear (-t))
    (LinearMap.ext (by intro x; simpa only [neg_neg] using shift_neg (-t) x))
    (LinearMap.ext (shift_neg t))
  preserves := by
    intro u v
    change pair (shiftLinear t u) (shiftLinear t v) = _
    simp only [shiftLinear,LinearMap.coe_mk,AddHom.coe_mk,pair,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [real_inner_comm t u.1]
    ring
  act := Equiv.optionCongr (Equiv.addRight t)
  weight := fun _ => 1
  pos := fun _ => one_pos
  action := by
    intro x
    rw [one_smul]
    cases x with
    | none =>
      change shiftLinear t (ray none) = ray none
      simp [shiftLinear,ray]
    | some x =>
      change shiftLinear t (ray (some x)) = ray (some (x+t))
      simp only [shiftLinear,LinearMap.coe_mk,AddHom.coe_mk,ray,one_smul,norm_add_sq_real]
      rw [real_inner_comm x t]
      exact Prod.ext rfl (Prod.ext rfl (by ring))

theorem translation_some (t x : E) :
    (translation t).act (some x) = some (x+t) := rfl

theorem translation_none (t : E) :
    (translation t).act none = none := rfl

end CutOverlaps.Lorentz
end

/-! Forward invariance of finite attractor points gives invariance
onto the entire smallest generalized sphere. No open neighbourhood,
orientation choice, or analytic continuation is involved. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Lift
variable (F : Lift E) {K : Set E} (V : Submodule ℝ (Space E))

def image := V.map F.linear.toLinearMap

theorem mem_image (u : Space E) : F.linear u ∈ F.image V ↔ u ∈ V :=
  ⟨fun ⟨_,h,e⟩ => F.linear.injective e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem mem_sphere (x : Option E) : F.act x ∈ sphere (F.image V) ↔ x ∈ sphere V := by
  change ray (F.act x) ∈ F.image V ↔ ray x ∈ V
  rw [←(F.image V).smul_mem_iff (F.pos x).ne',←F.action,F.mem_image]

theorem sphere_image : F.act '' sphere V = sphere (F.image V) := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx => (F.mem_sphere V x).mpr hx) ?_
  intro y hy
  obtain ⟨x,rfl⟩ := F.act.surjective y
  exact ⟨x,(F.mem_sphere V _).mp hy,rfl⟩

theorem rank_image : Module.finrank ℝ (F.image V) = Module.finrank ℝ V :=
  F.linear.finrank_map_eq V

/-- A globally defined sphere map can fail to have a finite value at
a pole; the condition explicitly excludes such a pole on K. -/
def forward (K : Set E) : Prop :=
  ∀ x ∈ K, ∃ y ∈ K, F.act (some x) = some y

theorem on_span (inv : F.forward K) : F.image (hull K) ≤ hull K := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply sphere_minimal.mpr
  intro x hx
  obtain ⟨y,hy,eq⟩ := inv _ hx
  change F.linear (ray (some x)) ∈ hull K
  rw [F.action,eq]
  exact (hull K).smul_mem _ (in_hull hy)

theorem span_onto [FiniteDimensional ℝ E] (inv : F.forward K) :
    F.image (hull K) = hull K :=
  Submodule.eq_of_le_of_finrank_eq (F.on_span inv) (F.rank_image _)

theorem sphere_onto [FiniteDimensional ℝ E] (inv : F.forward K) :
    F.act '' sphere (hull K) = sphere (hull K) := by
  rw [F.sphere_image,F.span_onto inv]

theorem forward_mul {G : Lift E} (hf : F.forward K) (hg : G.forward K) :
    (F*G).forward K := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := hg _ hx
  obtain ⟨z,hz,ez⟩ := hf _ hy
  exact ⟨z,hz,by rw [F.act_mul,eq,ez]⟩

end Lift

end CutOverlaps.Lorentz
end

/-! Elementary Möbius maps on the compactification, both orientations.
The action supplied by any finite expression has a Lorentz lift. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

inductive Mobius : (Option E → Option E) → Prop
  | shift (t : E) : Mobius (Option.map fun x => x + t)
  | rotate (U : E ≃ₗᵢ[ℝ] E) : Mobius (Option.map U)
  | shrink (r : ℝ) (pos : 0 < r) : Mobius (Option.map fun x => r • x)
  | invert : Mobius flipPoint
  | comp {f g : Option E → Option E} : Mobius f → Mobius g → Mobius (f ∘ g)

theorem Mobius.lift {f : Option E → Option E} (h : Mobius f) : ∃ F : Lift E, ⇑F.act = f := by
  induction h with
  | shift t => exact ⟨translation t,rfl⟩
  | rotate U => exact ⟨orthogonal U,rfl⟩
  | shrink r pos => exact ⟨dilation r pos,rfl⟩
  | invert => exact ⟨inversion,rfl⟩
  | comp _ _ ih jh =>
    obtain ⟨F,rfl⟩ := ih
    obtain ⟨G,rfl⟩ := jh
    exact ⟨F*G,rfl⟩

theorem Mobius.family {A : Type*} (g : A → Option E → Option E)
    (mob : ∀ i, Mobius (g i)) {K : Set E}
    (inv : ∀ i, MapsTo (g i) (some '' K) (some '' K)) :
    ∃ f : A → Lift E, (∀ i, ⇑(f i).act = g i) ∧ ∀ i, (f i).forward K := by
  choose f acts using fun i => (mob i).lift
  refine ⟨f,acts,?_⟩
  intro i x hx
  obtain ⟨y,hy,e⟩ := inv i (mem_image_of_mem some hx)
  exact ⟨y,hy,(congrFun (acts i) _).trans e.symm⟩

end CutOverlaps.Lorentz
end
