import CutOverlaps.ConformalBoosts
import CutOverlaps.ConformalCoding
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! The restricted Lorentz form is nondegenerate even when the
original attractor spans a proper generalized sphere. We work on
the real span and normalize an orthogonal basis over the complex numbers. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def restrictedForm (K : Set E) : LinearMap.BilinForm ℝ (hull K) :=
  LinearMap.mk₂ ℝ (fun u v => pair u.val v.val)
    (fun x y z => pair_add _ _ _)
    (fun c x y => by
      change pair (c • x.val) y.val = c * pair x.val y.val
      simpa only [one_smul,mul_one] using pair_smul c 1 x.val y.val)
    (fun x y z => by
      change pair x.val (y.val+z.val) = _
      rw [pair_comm,pair_add,pair_comm y.val,pair_comm z.val])
    (fun c x y => by
      change pair x.val (c • y.val) = c * pair x.val y.val
      simpa only [one_smul,one_mul] using pair_smul 1 c x.val y.val)

theorem restricted_symm (K : Set E) : LinearMap.IsSymm (restrictedForm K) :=
  ⟨fun _ _ => pair_comm _ _⟩

theorem restricted_sep {K : Set E} (rich : Rich K) : (restrictedForm K).SeparatingLeft := by
  obtain ⟨c⟩ := Chart.exists_of_rich rich
  intro x hx
  have z : perp (hull K) x.val := fun y hy => hx ⟨y,hy⟩
  obtain ⟨v,e⟩ := c.normal_all z
  have hv : ⟪v,v⟫ = 0 := by
    rw [←c.normal_pair,e]
    exact hx x
  have : v = 0 := inner_self_eq_zero.mp hv
  subst v
  rw [map_zero] at e
  exact Subtype.ext e.symm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

structure Frame (B : LinearMap.BilinForm ℝ V) where
  basis : Basis (Fin (finrank ℝ V)) ℝ V
  orth : B.IsOrthoᵢ basis
  root : Fin (finrank ℝ V) → ℂ
  square : ∀ i, root i ^ 2 = (B (basis i) (basis i) : ℂ)
  nz : ∀ i, root i ≠ 0

theorem frame_exists [FiniteDimensional ℝ V] (sym : LinearMap.IsSymm B)
    (sep : B.SeparatingLeft) : Nonempty (Frame B) := by
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis sym
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (B (b i) (b i) : ℂ) zero_lt_two
  refine ⟨⟨b,hb,r,hr,?_⟩⟩
  intro i h
  have ne : B (b i) (b i) ≠ 0 := hb.not_isOrtho_basis_self_of_separatingLeft sep i
  have : (B (b i) (b i) : ℂ) ≠ 0 := by exact_mod_cast ne
  exact this (by rw [←hr,h,zero_pow (by decide : 2 ≠ 0)])

theorem hull_frame [FiniteDimensional ℝ E] {K : Set E} (rich : Rich K) :
    Nonempty (Frame (restrictedForm K)) := frame_exists (restricted_symm K) (restricted_sep rich)

namespace Frame

abbrev Idx (V : Type*) [AddCommGroup V] [Module ℝ V] := Fin (finrank ℝ V)

variable (d : Frame B)

def coord : V →ₗ[ℝ] Col (Idx V) where
  toFun x i := (d.basis.repr x i : ℂ) * d.root i
  map_add' := by
    intro x y
    ext i
    simp [add_mul]
  map_smul' := by
    intro c x
    funext i
    simp [mul_assoc]

theorem coord_apply (x : V) (i : Idx V) :
    d.coord x i = (d.basis.repr x i : ℂ) * d.root i := rfl

theorem coord_axis (i : Idx V) :
    d.coord (d.basis i) = d.root i • Escape.axis i := by
  funext j
  rw [coord_apply,Basis.repr_self]
  by_cases e : j = i
  · subst j
    simp [Escape.axis]
  simp [Escape.axis,e]

theorem coord_inj : Function.Injective d.coord := by
  intro x y e
  apply d.basis.ext_elem
  intro i
  have h := congrFun e i
  rw [coord_apply,coord_apply] at h
  exact Complex.ofReal_injective (mul_right_cancel₀ (d.nz _) h)

theorem value (i : Idx V) (y : V) :
    B (d.basis i) y = d.basis.repr y i * B (d.basis i) (d.basis i) := by
  conv_lhs => rw [←d.basis.sum_repr y,map_sum]
  rw [Finset.sum_eq_single i]
  · rw [map_smul,smul_eq_mul]
  · intro j _ ne
    have orth : B (d.basis i) (d.basis j) = 0 := d.orth ne.symm
    rw [map_smul,orth,smul_zero]
  · simp

theorem coord_pair (x y : V) : d.coord x ⬝ᵥ d.coord y = (B x y : ℂ) := by
  conv_rhs => rw [←d.basis.sum_repr x,map_sum,LinearMap.sum_apply,Complex.ofReal_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [coord_apply,coord_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,d.value i,
    Complex.ofReal_mul,Complex.ofReal_mul,←d.square]
  ring

end Frame

end CutOverlaps.Lorentz
end

/-! Coordinate matrices and preservation of the complex dot product.
The vector coordinates span the complex space after scalar extension. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

namespace Frame

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
variable (d : Frame B)

theorem axis_std (i : Idx V) : Escape.axis i = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Escape.axis]
  simp [Escape.axis,h]

def matrix (L : V →ₗ[ℝ] V) : Op (Idx V) :=
  Matrix.of fun i j => (d.root j)⁻¹ * d.coord (L (d.basis j)) i

theorem apply_basis (L : V →ₗ[ℝ] V) (i : Idx V) :
    d.matrix L *ᵥ d.coord (d.basis i) = d.coord (L (d.basis i)) := by
  rw [coord_axis,mulVec_smul,axis_std,mulVec_single_one]
  funext j
  simp [matrix,Matrix.col_apply,d.nz]

theorem real_scale (c : ℝ) (u : Col (Idx V)) : c • u = (c : ℂ) • u := by
  funext j
  exact Complex.real_smul

theorem apply (L : V →ₗ[ℝ] V) (x : V) :
    d.matrix L *ᵥ d.coord x = d.coord (L x) := by
  let N : V →ₗ[ℝ] Col (Idx V) :=
    { toFun := fun y => d.matrix L *ᵥ d.coord y
      map_add' := fun x y => by rw [map_add,mulVec_add]
      map_smul' := fun c y => by
        rw [map_smul,RingHom.id_apply,real_scale,mulVec_smul]
        exact (real_scale (V := V) c _).symm }
  have h : N = d.coord.comp L := by
    apply d.basis.ext
    exact fun i => d.apply_basis L i
  exact DFunLike.congr_fun h x

theorem ext {A C : Op (Idx V)} (h : ∀ x, A *ᵥ d.coord x = C *ᵥ d.coord x) : A = C := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have e := h (d.basis i)
  rw [coord_axis,axis_std,mulVec_smul,mulVec_smul] at e
  exact smul_right_injective _ (d.nz i) e

theorem orthogonal {L : V →ₗ[ℝ] V} (h : ∀ x y, B (L x) (L y) = B x y) :
    (d.matrix L)ᵀ * d.matrix L = 1 := by
  have e (x y : V) :
      (d.matrix L *ᵥ d.coord x) ⬝ᵥ (d.matrix L *ᵥ d.coord y) = d.coord x ⬝ᵥ d.coord y := by
    rw [d.apply,d.apply,d.coord_pair,d.coord_pair,h]
  ext i j
  have z := e (d.basis i) (d.basis j)
  rw [d.coord_axis,d.coord_axis,mulVec_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_dotProduct,dotProduct_smul] at z
  have eq := smul_right_injective _ (d.nz j) (smul_right_injective _ (d.nz i) z)
  rw [axis_std,axis_std,mulVec_single_one,mulVec_single_one,single_dotProduct,
    one_mul,Pi.single_apply] at eq
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Matrix.col_apply,
    dotProduct] using eq

theorem matrix_mul (L N : V →ₗ[ℝ] V) :
    d.matrix (L.comp N) = d.matrix L * d.matrix N := by
  apply d.ext
  intro x
  rw [←mulVec_mulVec,d.apply,d.apply,d.apply,LinearMap.comp_apply]

theorem matrix_one : d.matrix LinearMap.id = 1 := by
  apply d.ext
  intro x
  rw [d.apply,LinearMap.id_apply,one_mulVec]

theorem matrix_inj : Function.Injective d.matrix := by
  intro L N e
  apply LinearMap.ext
  intro x
  apply d.coord_inj
  rw [←d.apply,←d.apply,e]

theorem coord_total : Submodule.span ℂ (Set.range d.coord) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have eq : ∑ i, x i • Escape.axis i = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [Escape.axis]
    · intro i _ ne
      simp [Escape.axis,Ne.symm ne]
    · simp
  rw [←eq]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have w := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := d.coord) (d.basis i))
  rw [d.coord_axis] at w
  exact (Submodule.smul_mem_iff _ (d.nz i)).mp w

end Frame

end CutOverlaps.Lorentz
end

/-! A common complex orthogonal representation of all words on
the actual Lorentz span. Matrix equality is exactly the equivalence
used by the intrinsic count, including across different lengths. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

def Lift.onHull (F : Lift E) (h : F.forward K) : hull K →ₗ[ℝ] hull K :=
  F.linear.toLinearMap.restrict (fun u hu => F.on_span h ⟨u,hu,rfl⟩)

theorem Lift.onHull_apply (F : Lift E) (h : F.forward K) (u : hull K) :
    (F.onHull h u).val = F.linear u.val := rfl

theorem Lift.onHull_pair (F : Lift E) (h : F.forward K) (u v : hull K) :
    restrictedForm K (F.onHull h u) (F.onHull h v) = restrictedForm K u v :=
  F.preserves _ _

abbrev Coordinates (K : Set E) := Frame (restrictedForm K)

abbrev Axes (K : Set E) := Frame.Idx (hull K)

theorem axes_card [FiniteDimensional ℝ E] (rich : Rich K) : 3 ≤ Fintype.card (Axes K) := by
  obtain ⟨c⟩ := Chart.exists_of_rich rich
  change 3 ≤ Fintype.card (Fin (finrank ℝ (hull K)))
  rw [Fintype.card_fin,c.rank]
  have := c.rank_pos rich
  omega

def identityOp (ι : Type*) : Op ι := 1

theorem identityOp_eq (ι : Type*) [DecidableEq ι] : identityOp ι = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [identityOp]
  simp [identityOp,e]

namespace Frame

variable (d : Coordinates K) (f : A → Lift E) (h : ∀ i, (f i).forward K)

def letters (i : A) : Op (Axes K) := d.matrix ((f i).onHull (h i))

theorem letters_orth (i : A) :
    (d.letters f h i)ᵀ * d.letters f h i = 1 :=
  d.orthogonal ((f i).onHull_pair (h i))

theorem letters_read (w : List A) :
    read (d.letters f h) w = d.matrix ((product f w).onHull (product_forward f h w)) := by
  induction w with
  | nil =>
    change identityOp _ = d.matrix LinearMap.id
    rw [identityOp_eq,d.matrix_one]
  | cons i v ih =>
    rw [read_cons,ih,letters,←d.matrix_mul]
    rfl

theorem read_coord (w : List A) (x : hull K) :
    read (d.letters f h) w *ᵥ d.coord x =
    d.coord ((product f w).onHull (product_forward f h w) x) := by
  rw [d.letters_read,d.apply]

theorem letters_eq (rich : Rich K) (v w : List A) :
    read (d.letters f h) v = read (d.letters f h) w ↔
    EqOn (product f v).act (product f w).act (sphere (hull K)) := by
  rw [d.letters_read,d.letters_read,d.matrix_inj.eq_iff,Lift.lift_iff _ _ rich]
  constructor
  · intro e x hx
    exact congrArg Subtype.val (DFunLike.congr_fun e ⟨x,hx⟩)
  intro e
  exact LinearMap.ext fun x => Subtype.ext (e x.property)

theorem letters_dense [Nonempty A] [FiniteDimensional ℝ E] (rich : Rich K)
    (z : Escape.ZDense (Escape.oriented (d.letters f h))) : Dense (d.letters f h) 2 := by
  apply Escape.dense (axes_card rich) _ z
  intro i
  exact (d.letters_orth f h i).trans (identityOp_eq _).symm

end Frame

theorem OpenFamily.representation [FiniteDimensional ℝ E] [Nontrivial E]
    [Finite A] [Nonempty A] {Ω : Set E} {g : A → Option E → Option E}
    (family : OpenFamily Ω g) {o : E} (ho : o ∈ Ω)
    (moves : ¬ ∃ x : Option E, ∀ i, g i x = x) :
    ∃ (f : A → Lift E) (h : ∀ i, (f i).forward (attractor g o))
      (d : Coordinates (attractor g o)), (∀ i, ⇑(f i).act = g i) ∧
      3 ≤ Fintype.card (Axes (attractor g o)) ∧
      (∀ i, (d.letters f h i)ᵀ * d.letters f h i = 1) ∧
      (∀ v w : List A, read (d.letters f h) v = read (d.letters f h) w ↔
        ∀ x ∈ attractor g o, (product f v).act (some x) = (product f w).act (some x)) := by
  have rich := rich_infinite (family.infinite ho
    (by rintro ⟨x,_,hx⟩; exact moves ⟨some x,hx⟩))
  obtain ⟨f,fg,h⟩ := Mobius.family g family.mob (family.forward ho)
  obtain ⟨d⟩ := hull_frame rich
  exact ⟨f,h,d,fg,axes_card rich,d.letters_orth f h,fun v w =>
    (d.letters_eq f h rich v w).trans (Lift.restriction_iff _ _ rich).symm⟩

end CutOverlaps.Lorentz
end

/-! The reciprocal eigenline exists on the restricted span.
No spectral theorem for the indefinite form is required. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
variable {L : V →ₗ[ℝ] V} {u v : V} {r : ℝ}

theorem reciprocal_eigen [FiniteDimensional ℝ V] (sep : B.SeparatingLeft)
    (iso : ∀ x y, B (L x) (L y) = B x y) (ne : u ≠ 0) (hr : 1 < r)
    (eig : L u = r • u) : ∃ v : V, v ≠ 0 ∧ L v = r⁻¹ • v ∧ B v v = 0 := by
  have pos : 0 < r := zero_lt_one.trans hr
  let G := L - r⁻¹ • LinearMap.id
  have bad : ¬Function.Surjective G := by
    intro sur
    apply ne
    apply sep
    intro y
    obtain ⟨x,rfl⟩ := sur y
    have e := iso u x
    rw [eig,map_smul,LinearMap.smul_apply,smul_eq_mul] at e
    change B u (L x - r⁻¹ • x) = 0
    rw [map_sub,map_smul,smul_eq_mul,←e,inv_mul_cancel_left₀ pos.ne',sub_self]
  rw [←LinearMap.injective_iff_surjective] at bad
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,e,n⟩ := bad
  let v := x-y
  have b : L v = r⁻¹ • v := sub_eq_zero.mp (show G v = 0 by rw [show v=x-y from rfl,map_sub,e,sub_self])
  refine ⟨v,sub_ne_zero.mpr n,b,?_⟩
  have eq := iso v v
  simp only [b,map_smul,LinearMap.smul_apply,smul_eq_mul] at eq
  have small : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have a : r⁻¹ * r⁻¹ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (inv_nonneg.mpr pos.le)
    small small.le
  exact (mul_eq_zero.mp (show (r⁻¹*r⁻¹-1)*B v v = 0 by linear_combination eq)).resolve_left
    (sub_ne_zero.mpr a.ne)

structure Split (B : LinearMap.BilinForm ℝ V) (L : V →ₗ[ℝ] V) (u v : V) (r : ℝ) : Prop where
  sym : ∀ x y, B x y = B y x
  iso : ∀ x y, B (L x) (L y) = B x y
  grow : 1 < r
  left : B u u = 0
  right : B v v = 0
  cross : B u v = 1
  first : L u = r • u
  second : L v = r⁻¹ • v

end CutOverlaps.Lorentz
end

/-! Nonzero real isotropic vectors in the restricted space represent
points on the original sphere, including the point at infinity. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

def pointRay {x : E} (hx : x ∈ K) : hull K := ⟨ray (some x), in_hull hx⟩

theorem pointRay_ne {x : E} (hx : x ∈ K) : pointRay hx ≠ 0 := by
  intro e
  have h := congrArg (fun t : hull K => t.val.2.1) e
  exact one_ne_zero (α := ℝ) h

def Represents (u : hull K) (p : Option E) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ u.val = r • ray p

theorem pointRay_rep {x : E} (hx : x ∈ K) : Represents (pointRay hx) (some x) :=
  ⟨1,one_ne_zero,(one_smul _ _).symm⟩

theorem null_rep {u : hull K} (nz : u ≠ 0) (iso : restrictedForm K u u = 0) :
    ∃ p : Option E, Represents u p := by
  let x := u.val.1
  let a := u.val.2.1
  let b := u.val.2.2
  change ⟪x,x⟫ - a*b - b*a = 0 at iso
  by_cases h : a = 0
  · have z : x = 0 := inner_self_eq_zero.mp (by simpa only [h,zero_mul,mul_zero,sub_zero] using iso)
    have e : u.val = b • ray none := by
      change (x,a,b) = b • (0,(0:ℝ),(1:ℝ))
      simp [h,z]
    refine ⟨none,b,fun hb => nz ?_,e⟩
    exact Subtype.ext (by rw [e,hb,zero_smul]; rfl)
  refine ⟨some (a⁻¹ • x),a,h,?_⟩
  change (x,a,b) = a • (a⁻¹ • x,(1:ℝ),‖a⁻¹ • x‖^2 / 2)
  simp only [Prod.smul_mk,smul_inv_smul₀ h,smul_eq_mul,mul_one,Prod.mk.injEq,true_and]
  rw [←real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_right]
  field_simp
  nlinarith

namespace Represents
variable {u v : hull K} {p q : Option E}

theorem smul (r : ℝ) (hr : r ≠ 0) (x : Represents u p) : Represents (r • u) p := by
  obtain ⟨s,hs,eq⟩ := x
  exact ⟨_,mul_ne_zero hr hs,by rw [Submodule.coe_smul_of_tower,eq,smul_smul]⟩

theorem act (F : Lift E) (h : F.forward K) (x : Represents u p) :
    Represents (F.onHull h u) (F.act p) := by
  obtain ⟨s,hs,eq⟩ := x
  exact ⟨_,mul_ne_zero hs (F.pos p).ne',by rw [Lift.onHull_apply,eq,map_smul,F.action,smul_smul]⟩

theorem zero (x : Represents u p) (y : Represents v q) : restrictedForm K u v = 0 ↔ p = q := by
  obtain ⟨a,ha,e⟩ := x
  obtain ⟨b,hb,f⟩ := y
  change pair u.val v.val = 0 ↔ _
  rw [e,f,pair_smul,mul_eq_zero,or_iff_right (mul_ne_zero ha hb)]
  exact ⟨fun eq => Classical.byContradiction fun ne => (negative ne).ne eq,
    fun eq => by rw [eq,null]⟩

theorem dot (d : Coordinates K) (x : Represents u p) (y : Represents v q) :
    d.coord u ⬝ᵥ d.coord v = 0 ↔ p = q := by
  rw [d.coord_pair,Complex.ofReal_eq_zero]
  exact x.zero y

theorem eigen (F : Lift E) (h : F.forward K) (x : Represents u p) {r : ℝ}
    (e : F.onHull h u = r • u) : F.act p = p ∧ F.weight p = r := by
  obtain ⟨a,ha,eq⟩ := x
  apply ray_injective (F.pos p)
  have t := congrArg Subtype.val e
  change F.linear u.val = r • u.val at t
  rw [eq,map_smul,F.action,smul_comm r a] at t
  simpa only [inv_smul_smul₀ ha] using congrArg (fun v : Space E => a⁻¹ • v) t

end Represents

namespace Frame
variable (d : Coordinates K)

def pt (x : K) := d.coord (pointRay x.property)

theorem pt_ne (x : K) : d.pt x ≠ 0 := by
  intro eq
  exact pointRay_ne x.property (d.coord_inj (eq.trans d.coord.map_zero.symm))

theorem pt_dot (x y : K) : d.pt x ⬝ᵥ d.pt y = 0 ↔ x = y := by
  rw [pt,pt,(pointRay_rep x.property).dot d (pointRay_rep y.property),Option.some.injEq,
    Subtype.val_inj]

theorem read_pt (f : A → Lift E) (h : ∀ i, (f i).forward K) (w : List A)
    (x y : K) (e : (product f w).act (some x.val) = some y.val) :
    read (d.letters f h) w *ᵥ d.pt x =
      ((product f w).weight (some x.val) : ℂ) • d.pt y := by
  rw [pt,pt,d.read_coord,←real_scale,←map_smul]
  apply congrArg d.coord
  apply Subtype.ext
  change (product f w).linear (ray (some x.val)) =
    (product f w).weight (some x.val) • ray (some y.val)
  rw [Lift.action,e]

end Frame

end CutOverlaps.Lorentz
end

/-! Remove the two eigenvalues and leave the orthogonal factor
unchanged on the complementary subspace. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
variable {L : V →ₗ[ℝ] V} {u v : V} {r : ℝ}

namespace Split

def rotation (B : LinearMap.BilinForm ℝ V) (L : V →ₗ[ℝ] V) (u v : V) (r : ℝ) :
    V →ₗ[ℝ] V :=
  L - (r-1) • (B v).smulRight u - (r⁻¹-1) • (B u).smulRight v

theorem rot_apply (x : V) :
    rotation B L u v r x = L x - ((r-1)*B v x) • u - ((r⁻¹-1)*B u x) • v := by
  simp only [rotation,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_smul]

variable (s : Split B L u v r)
include s

theorem nz : r ≠ 0 := (zero_lt_one.trans s.grow).ne'

theorem left_val (x : V) : B u (L x) = r⁻¹ * B u x := by
  have t := s.iso u x
  rw [s.first,map_smul,LinearMap.smul_apply,smul_eq_mul] at t
  rw [←t,inv_mul_cancel_left₀ s.nz]

theorem right_val (x : V) : B v (L x) = r * B v x := by
  have t := s.iso v x
  rw [s.second,map_smul,LinearMap.smul_apply,smul_eq_mul] at t
  rw [←t,mul_inv_cancel_left₀ s.nz]

theorem rot_u : rotation B L u v r u = u := by
  rw [rot_apply,s.first,s.sym v u,s.cross,s.left,mul_one,mul_zero,zero_smul,sub_zero,
    sub_smul,one_smul,sub_sub_cancel]

theorem rot_v : rotation B L u v r v = v := by
  rw [rot_apply,s.second,s.cross,s.right,mul_one,mul_zero,zero_smul,sub_zero,
    sub_smul,one_smul,sub_sub_cancel]

theorem reverse : B v u = 1 := (s.sym _ _).trans s.cross

theorem rot_iso (x y : V) :
    B (rotation B L u v r x) (rotation B L u v r y) = B x y := by
  simp only [rot_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    s.iso,s.left_val,s.right_val,s.left,s.right,s.cross,s.reverse,s.sym (L x) u,s.sym (L x) v]
  field_simp [s.nz]
  ring

theorem rot_pow (n : ℕ) (x y : V) :
    B ((rotation B L u v r ^ n) x) ((rotation B L u v r ^ n) y) = B x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,s.rot_iso,ih]

theorem preserve_pow (n : ℕ) (x : V) :
    B u ((rotation B L u v r ^ n) x) = B u x ∧ B v ((rotation B L u v r ^ n) x) = B v x := by
  have eu : (rotation B L u v r ^ n) u = u := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,s.rot_u]
  have ev : (rotation B L u v r ^ n) v = v := by
    clear eu
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,s.rot_v]
  have h := s.rot_pow n u x
  have k := s.rot_pow n v x
  rw [eu] at h
  rw [ev] at k
  exact ⟨h,k⟩

theorem power (n : ℕ) (x : V) : (L^n) x =
    (rotation B L u v r ^ n) x + ((r^n-1)*B v x) • u + (((r⁻¹)^n-1)*B u x) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (rotation ..),Module.End.mul_apply,Module.End.mul_apply,ih,
      map_add,map_add,map_smul,map_smul,s.first,s.second,rot_apply,
      (s.preserve_pow n x).1,(s.preserve_pow n x).2,pow_succ,pow_succ]
    module
end Split

end CutOverlaps.Lorentz
end

/-! At a fixed point in the compact core the Lorentz weight is
strictly larger than one. Every generator has such a fixed point. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

namespace Core
variable (q : Core Ω f)

theorem growth {x : E} (hx : x ∈ q.I) {i : A} (e : (f i).act (some x) = some x) :
    1 < (f i).weight (some x) := by
  have small : Tendsto (fun n : ℕ => q.c.constant * q.c.ratio ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one q.c.ratio_pos.le q.c.ratio_lt).const_mul q.c.constant
  obtain ⟨n,hn⟩ := (small.eventually (gt_mem_nhds zero_lt_one)).exists
  have bound := q.decay (List.replicate n i) hx
  rw [List.length_replicate] at bound
  have power (k : ℕ) : (product f (List.replicate k i)).act (some x) = some x ∧
      (product f (List.replicate k i)).scale (some x) = (f i).scale (some x) ^ k := by
    induction k with
    | zero =>
      rw [List.replicate_zero,product,pow_zero]
      exact ⟨rfl,inv_one⟩
    | succ k ih =>
      rw [List.replicate_succ,product,Lift.act_mul,Lift.scale_mul,ih.1,ih.2,e,pow_succ']
      exact ⟨rfl,rfl⟩
  rw [(power n).2] at bound
  by_contra! b
  have a : 1 ≤ (f i).scale (some x) := (one_le_inv₀ ((f i).pos _)).mpr b
  exact (one_le_pow₀ a).not_gt (bound.trans_lt hn)

variable [FiniteDimensional ℝ E] (ho : o ∈ Ω)
include q ho in
theorem fixed (i : A) : ∃ x ∈ range (point f o), (f i).act (some x) = some x := by
  let w : Path A := fun _ => i
  refine ⟨_,mem_range_self w,?_⟩
  rw [Lift.eval_eq _ (q.acts i) (q.member ho w)]
  exact congrArg some (q.step_point ho w)
end Core

end CutOverlaps.Lorentz
end

/-! Prefix approximants from one seed span the same complex space
as the entire attractor. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

omit [InnerProductSpace ℝ E] in
theorem ray_cont : Continuous (fun x : E => ray (some x)) := by
  simp only [ray]
  fun_prop

namespace Frame

variable (d : Coordinates K)

def realPreimage (U : Submodule ℂ (Col (Axes K))) : Submodule ℝ (hull K) where
  carrier := {x | d.coord x ∈ U}
  zero_mem' := by change d.coord 0 ∈ U; rw [map_zero]; exact U.zero_mem
  add_mem' := by
    intro x y hx hy
    change d.coord (x+y) ∈ U
    rw [map_add]
    exact U.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change d.coord (c • x) ∈ U
    rw [map_smul,Frame.real_scale]
    exact U.smul_mem _ hx

theorem coords_total (U : Submodule ℂ (Col (Axes K)))
    (all : ∀ x ∈ K, ray (some x) ∈
      (d.realPreimage U).map (hull K).subtype) : U = ⊤ := by
  rw [eq_top_iff,←d.coord_total,Submodule.span_le]
  rintro _ ⟨y,rfl⟩
  obtain ⟨z,hz,e⟩ := ((sphere_minimal (V := (d.realPreimage U).map (hull K).subtype)).mpr all) y.property
  have h : z = y := Subtype.ext e
  subst z
  exact hz

theorem orbit_total [FiniteDimensional ℝ E] {x : E} (hx : x ∈ K)
    (h : ∀ i, (f i).forward K) (q : Core Ω f)
    (ho : o ∈ Ω) (K_eq : K = range (Core.point f o)) :
    Submodule.span ℂ {v | ∃ M ∈ range (read (d.letters f h)), M *ᵥ d.coord (pointRay hx) = v}
      = ⊤ := by
  let U := Submodule.span ℂ
    {v | ∃ M ∈ range (read (d.letters f h)), M *ᵥ d.coord (pointRay hx) = v}
  let T := (d.realPreimage U).map (hull K).subtype
  apply d.coords_total
  intro y hy
  rw [K_eq] at hy
  obtain ⟨w,rfl⟩ := hy
  have hx' : x ∈ Ω := q.inside (q.range_inside ho (K_eq ▸ hx))
  rw [q.same ho hx' w]
  apply T.closed_of_finiteDimensional.mem_of_tendsto
    ((ray_cont.continuousAt.tendsto).comp (q.tends hx' w))
  filter_upwards with n
  let t := List.ofFn (block 0 n w)
  let F := product f t
  let z := F.onHull (product_forward f h t) (pointRay hx)
  have hz : z.val ∈ T := by
    refine ⟨z,?_,rfl⟩
    change d.coord z ∈ U
    exact Submodule.subset_span (R := ℂ) ⟨_,mem_range_self t,d.read_coord f h t _⟩
  have z_eq : z.val = F.weight (some x) • ray (some (evaluate F.act x)) := by
    change F.linear (ray (some x)) = _
    rw [F.action,F.eval_eq (product_forward f h t) hx]
  rw [z_eq] at hz
  change ray (some (evaluate (multiply f n w).act x)) ∈ T
  rw [←product_path]
  exact (T.smul_mem_iff (F.pos _).ne').mp hz

end Frame

end CutOverlaps.Lorentz
end

/-! In the chart sending the two poles to infinity and zero, the
residual factor preserves the product norm. Thus its powers stay
in a compact set, also after passage to the complex coordinates. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Split

theorem norm_eq {x y : Space E} (h : pair x x = pair y y)
    (a : pair (ray none) x = pair (ray none) y)
    (b : pair (ray (some 0)) x = pair (ray (some 0)) y) : ‖x‖ = ‖y‖ := by
  have ha : x.2.1 = y.2.1 := by simpa [pair,ray] using a
  have hb : x.2.2 = y.2.2 := by simpa [pair,ray] using b
  have e : ‖x.1‖ ^ 2 = ‖y.1‖ ^ 2 := by
    simpa [pair,ha,hb,real_inner_self_eq_norm_sq] using h
  have eq : ‖x.1‖ = ‖y.1‖ := by
    nlinarith [norm_nonneg x.1,norm_nonneg y.1]
  rw [Prod.norm_def,Prod.norm_def y,Prod.norm_def,Prod.norm_def,eq,ha,hb]

variable {L : hull K →ₗ[ℝ] hull K} {u v : hull K} {r : ℝ}

theorem bounded [FiniteDimensional ℝ E] (s : Split (restrictedForm K) L u v r)
    (x : hull K) : ∃ U, IsCompact U ∧ ∀ n : ℕ, ((rotation (restrictedForm K) L u v r)^n) x ∈ U := by
  have hu : u ≠ 0 := by intro a; have h := s.cross; rw [a,map_zero] at h; exact zero_ne_one h
  have hv : v ≠ 0 := by intro a; have h := s.cross; rw [a,map_zero] at h; exact zero_ne_one h
  obtain ⟨p,z⟩ := null_rep hu s.left
  obtain ⟨q,w⟩ := null_rep hv s.right
  have ne : p ≠ q := fun eq => one_ne_zero (s.cross.symm.trans ((z.zero w).mpr eq))
  obtain ⟨F,inf,zero⟩ := two_points ne
  let H := F.linear.toLinearMap.comp (hull K).subtype
  have inj : Function.Injective H := fun _ _ e => Subtype.ext (F.linear.injective e)
  have c := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr inj)
  letI := FiniteDimensional.proper ℝ (Space E)
  refine ⟨_,c.isCompact_preimage (isCompact_closedBall (0 : Space E) ‖H x‖),?_⟩
  intro n
  let y := ((rotation (restrictedForm K) L u v r)^n) x
  change H y ∈ Metric.closedBall 0 ‖H x‖
  rw [Metric.mem_closedBall,dist_zero_right]
  have t {a : hull K} {m : Option E} (rep : Represents a m)
      (e : restrictedForm K a y = restrictedForm K a x) :
      pair (ray (F.act m)) (H y) = pair (ray (F.act m)) (H x) := by
    obtain ⟨b,hb,eq⟩ := rep
    have g : pair (F.linear a.val) (H y) = pair (F.linear a.val) (H x) :=
      (F.preserves ..).trans (e.trans (F.preserves ..).symm)
    rw [eq,map_smul,F.action,smul_smul] at g
    apply mul_left_cancel₀ (mul_ne_zero hb (F.pos m).ne')
    have aux (d : Space E) : pair ((b*F.weight m) • ray (F.act m)) d =
        b*F.weight m * pair (ray (F.act m)) d := by
      simpa only [one_smul,mul_one] using pair_smul (b * F.weight m) 1 (ray (F.act m)) d
    rwa [aux,aux] at g
  have a := t z (s.preserve_pow n x).1
  have b := t w (s.preserve_pow n x).2
  rw [inf] at a
  rw [zero] at b
  exact (norm_eq ((F.preserves ..).trans ((s.rot_pow n x x).trans (F.preserves ..).symm)) a b).le
end Split

end CutOverlaps.Lorentz
end

/-! Compact powers and the dilation identity in complex coordinates. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

namespace Frame
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : LinearMap.BilinForm ℝ V}

theorem compact_images [FiniteDimensional ℝ V] (d : Frame B)
    (T : ℕ → V →ₗ[ℝ] V) (b : ∀ x, ∃ U, IsCompact U ∧ ∀ n : ℕ, T n x ∈ U) :
    ∃ U, IsCompact U ∧ ∀ n, d.matrix (T n) ∈ U := by
  choose K hk mem using fun i => b (d.basis i)
  let f : (Idx V → V) → Op (Idx V) :=
    fun g => Matrix.of fun i j => (d.root j)⁻¹ * d.coord (g j) i
  have c : Continuous f := by
    apply continuous_matrix
    intro i j
    change Continuous (fun g : Idx V → V =>
      (d.root j)⁻¹ * (((d.basis.coord i) (g j) : ℂ) * d.root i))
    exact continuous_const.mul ((Complex.continuous_ofReal.comp
      ((d.basis.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))).mul
        continuous_const)
  refine ⟨_,(isCompact_univ_pi hk).image c,?_⟩
  intro n
  exact ⟨fun i => T n (d.basis i),fun i _ => mem i n,rfl⟩
end Frame

namespace Split
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
variable {L : V →ₗ[ℝ] V} {u v : V} {r : ℝ}

theorem matrix_power (s : Split B L u v r) (d : Frame B) (n : ℕ) :
    Axis.withScale (d.coord u) (d.coord v) (d.matrix (rotation B L u v r ^ n))
      ((r⁻¹ ^ n : ℝ) : ℂ) = d.matrix (L ^ n) := by
  apply d.ext
  intro x
  rw [Axis.withScale,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,vecMulVec_mulVec,
    vecMulVec_mulVec,d.apply,d.apply,s.power]
  have opp (a : ℂ) (w : Col (Frame.Idx V)) : MulOpposite.op a • w = a • w := by
    funext i
    exact mul_comm (w i) a
  simp only [opp,map_add,map_smul,d.coord_pair,Frame.real_scale,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,
    inv_pow,inv_inv,smul_smul]

theorem lifted {S : Set (Op (Frame.Idx V))} (s : Split B L u v r) (d : Frame B)
    (compact : ∃ U, IsCompact U ∧ ∀ n : ℕ, d.matrix (rotation B L u v r ^ n) ∈ U)
    (words : ∀ n : ℕ, d.matrix (L ^ n) ∈ S) :
    ∀ z : ℂ, z ≠ 0 → Axis.boost (d.coord u) (d.coord v) z ∈ Axis.closed S := by
  have small : Filter.Tendsto (fun n : ℕ => ((r⁻¹ ^ n : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (zero_lt_one.trans s.grow).le) (inv_lt_one_of_one_lt₀ s.grow))
  have add : ∀ n m : ℕ, d.matrix (rotation B L u v r ^ (n+m)) =
      d.matrix (rotation B L u v r ^ n) * d.matrix (rotation B L u v r ^ m) := by
    intro n m
    rw [pow_add]
    exact d.matrix_mul ..
  have ort : ∀ n : ℕ, (d.matrix (rotation B L u v r ^ n))ᵀ *
      d.matrix (rotation B L u v r ^ n) = identityOp _ :=
    fun n => (d.orthogonal (s.rot_pow n)).trans (identityOp_eq _).symm
  refine Axis.separate (R := fun n => d.matrix (rotation B L u v r ^ n))
    ((d.matrix_one).trans (identityOp_eq _).symm) (Axis.recurrent add ort compact small) ?_ ?_
  · intro n
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero s.nz))
  intro n
  rw [s.matrix_power]
  exact words n
end Split

end CutOverlaps.Lorentz
end

/-! Extract an attracting and repelling pair from the actual maps
and normalize their pairing to one. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

theorem Lift.poles [FiniteDimensional ℝ E] {F : Lift E} (h : F.forward K)
    (rich : Rich K) {x : E} (hx : x ∈ K) (fix : F.act (some x) = some x)
    (expands : ∀ y ∈ K, F.act (some y) = some y → 1 < F.weight (some y)) :
    ∃ v : hull K, ∃ p : Option E, Represents v p ∧ p ∉ some '' K ∧
      Split (restrictedForm K) (F.onHull h) (pointRay hx) v (F.weight (some x)) := by
  have e : F.onHull h (pointRay hx) = F.weight (some x) • pointRay hx := by
    apply Subtype.ext
    change F.linear (ray (some x)) = F.weight (some x) • ray (some x)
    rw [F.action,fix]
  have grow := expands x hx fix
  obtain ⟨w,nw,ew,iso⟩ := reciprocal_eigen (restricted_sep rich) (F.onHull_pair h)
    (pointRay_ne hx) grow e
  obtain ⟨p,rep⟩ := null_rep nw iso
  have outside : p ∉ some '' K := by
    rintro ⟨y,hy,rfl⟩
    obtain ⟨fy,r⟩ := rep.eigen F h ew
    exact (expands _ hy fy).not_ge (r.le.trans (inv_lt_one_of_one_lt₀ grow).le)
  let a := restrictedForm K (pointRay hx) w
  have ne : a ≠ 0 := fun az => outside
    ⟨x,hx,((pointRay_rep hx).zero rep).mp az⟩
  have rv := rep.smul a⁻¹ (inv_ne_zero ne)
  refine ⟨_,p,rv,outside,fun _ _ => pair_comm _ _,F.onHull_pair h,grow,
    null _,(rv.zero rv).mpr rfl,?_,e,?_⟩
  · rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ ne
  rw [map_smul,ew,smul_comm]

end CutOverlaps.Lorentz
end
