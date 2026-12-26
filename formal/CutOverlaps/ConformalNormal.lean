import CutOverlaps.ConformalAction
import CutOverlaps.Products
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MobiusOverlaps.Polynomial

/-! Once a generalized sphere contains the origin and infinity,
its Lorentz span splits into a Euclidean subspace and two null
coordinates. This also defines the intrinsic dimension. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Module

def horizontal : E →ₗ[ℝ] Space E :=
  LinearMap.inl ℝ E (ℝ × ℝ)

theorem horizontal_apply (x : E) : horizontal x = (x,0,0) := rfl

def plane (W : Submodule ℝ E) : Submodule ℝ (Space E) :=
  W.comap (LinearMap.fst ℝ E (ℝ × ℝ))

def planeEquiv (W : Submodule ℝ E) : (W × ℝ × ℝ) ≃ₗ[ℝ] plane W where
  toFun x := ⟨(x.1.val,x.2),x.1.property⟩
  invFun v := (⟨v.val.1,v.property⟩,v.val.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem rank_plane [FiniteDimensional ℝ E] (W : Submodule ℝ E) :
    finrank ℝ (plane W) = finrank ℝ W + 2 := by
  rw [←(planeEquiv W).finrank_eq]
  simp

theorem point_in_plane {W : Submodule ℝ E} {x : E} :
    some x ∈ sphere (plane W) ↔ x ∈ W := Iff.rfl

theorem infty_in_plane (W : Submodule ℝ E) : none ∈ sphere (plane W) :=
  W.zero_mem

theorem plane_of_axes (V : Submodule ℝ (Space E))
    (origin : some (0:E) ∈ sphere V) (inf : none ∈ sphere V) :
    V = plane (V.comap horizontal) := by
  have low : ((0:E),1,0) ∈ V := by
    change ray (some (0:E)) ∈ V at origin
    simpa [ray] using origin
  have high : ((0:E),0,1) ∈ V := inf
  have vertical (a b : ℝ) : ((0:E),a,b) ∈ V := by
    simpa using V.add_mem (V.smul_mem a low) (V.smul_mem b high)
  ext v
  obtain ⟨x,a,b⟩ := v
  change (x,a,b) ∈ V ↔ (x,0,0) ∈ V
  constructor
  · intro h
    simpa using V.sub_mem h (vertical a b)
  intro h
  simpa using V.add_mem h (vertical a b)

end CutOverlaps.Lorentz
end

/-! Algebraic flattening. The pole and origin can be prescribed
independently; this allows moving the pole off a compact support
before taking metric estimates. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Module

theorem pole (p : Option E) : ∃ F : Lift E, F.act p = none := by
  cases p with
  | none => exact ⟨1,rfl⟩
  | some p =>
    refine ⟨inversion * translation (-p),?_⟩
    rw [Lift.act_mul,translation_some,add_neg_cancel,inversion_zero]

theorem two_points {p q : Option E} (ne : p ≠ q) :
    ∃ F : Lift E, F.act p = none ∧ F.act q = some 0 := by
  obtain ⟨F,inf⟩ := pole p
  cases h : F.act q with
  | none => exact (ne (F.act.injective (inf.trans h.symm))).elim
  | some y =>
    refine ⟨translation (-y) * F,?_,?_⟩
    · rw [Lift.act_mul,inf,translation_none]
    rw [Lift.act_mul,h,translation_some,add_neg_cancel]

structure Chart (K : Set E) where
  change : Lift E
  W : Submodule ℝ E
  flat : change.image (hull K) = plane W

namespace Chart
variable {K : Set E}

theorem flatten {p q : Option E} (hp : p ∈ sphere (hull K)) (hq : q ∈ sphere (hull K))
    (ne : p ≠ q) : ∃ c : Chart K, c.change.act p = none ∧ c.change.act q = some 0 := by
  obtain ⟨F,inf,zero⟩ := two_points ne
  have hi := (F.mem_sphere _ _).mpr hp
  have hz := (F.mem_sphere _ _).mpr hq
  rw [inf] at hi
  rw [zero] at hz
  exact ⟨⟨F,_,plane_of_axes _ hz hi⟩,inf,zero⟩

theorem exists_of_rich (rich : Rich K) : Nonempty (Chart K) := by
  obtain ⟨x,hx⟩ := rich.1
  obtain ⟨y,hy,_,_,xy,_⟩ := rich.2 _ hx
  obtain ⟨c,_⟩ := flatten (K := K) (p := some x) (q := some y)
    (in_hull hx) (in_hull hy) (fun eq => xy (Option.some.inj eq))
  exact ⟨c⟩

variable (c : Chart K)

theorem membership (x : Option E) :
    c.change.act x ∈ sphere (plane c.W) ↔ x ∈ sphere (hull K) := by
  rw [←c.flat,c.change.mem_sphere]

theorem rank [FiniteDimensional ℝ E] : finrank ℝ (hull K) = finrank ℝ c.W + 2 := by
  rw [←c.change.rank_image,c.flat,rank_plane]

theorem live_frame (rich : Rich K) : ∃ d : Chart K, d.W ≠ ⊥ := by
  obtain ⟨x,hx⟩ := rich.1
  obtain ⟨y,hy,z,hz,xy,xz,yz⟩ := rich.2 _ hx
  obtain ⟨d,inf,zero⟩ := flatten (K := K) (p := some x) (q := some y)
    (in_hull hx) (in_hull hy) (fun eq => xy (Option.some.inj eq))
  refine ⟨d,fun empty => ?_⟩
  have hz' := (d.membership (some z)).mpr (in_hull hz)
  cases eq : d.change.act (some z) with
  | none => exact xz (Option.some.inj (d.change.act.injective (inf.trans eq.symm)))
  | some t =>
    rw [eq,point_in_plane,empty,Submodule.mem_bot] at hz'
    rw [hz'] at eq
    exact yz (Option.some.inj (d.change.act.injective (zero.trans eq.symm)))

theorem rank_pos [FiniteDimensional ℝ E] (rich : Rich K) : 0 < finrank ℝ c.W := by
  obtain ⟨d,live⟩ := live_frame rich
  have same := Nat.add_right_cancel (c.rank.symm.trans d.rank)
  rw [same]
  exact (Nat.zero_le _).trans_lt
    (Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr live))

end Chart

end CutOverlaps.Lorentz
end

/-! The Lorentz orthogonal complement of the flattened plane consists
of horizontal vectors with their Euclidean component in Wᗮ. The
original normal subspace inherits a positive definite inner product. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def perp (V : Submodule ℝ (Space E)) (u : Space E) : Prop :=
  ∀ v ∈ V, pair u v = 0

theorem perp_horizontal {W : Submodule ℝ E} {x : E} (hx : x ∈ Wᗮ) :
    perp (plane W) (horizontal x) := by
  intro v hv
  have h : ⟪x,v.1⟫ = 0 := (W.mem_orthogonal' _).mp hx _ hv
  simp [horizontal_apply,pair,h]

theorem horizontal_of_perp {W : Submodule ℝ E} {u : Space E} (h : perp (plane W) u) :
    ∃ x : Wᗮ, horizontal (x:E) = u := by
  obtain ⟨x,a,b⟩ := u
  have ha : a = 0 := by simpa [pair] using h ((0:E),0,1) W.zero_mem
  have hb : b = 0 := by simpa [pair] using h ((0:E),1,0) W.zero_mem
  subst a b
  refine ⟨⟨x,(W.mem_orthogonal' _).mpr ?_⟩,rfl⟩
  intro y hy
  simpa [pair] using h (y,0,0) hy

namespace Chart

variable {K : Set E} (c : Chart K)

def normal : c.Wᗮ →ₗ[ℝ] Space E :=
  c.change.linear.symm.toLinearMap.comp (horizontal.comp c.Wᗮ.subtype)

theorem normal_flat (x : c.Wᗮ) :
    c.change.linear (c.normal x) = horizontal (x:E) :=
  c.change.linear.apply_symm_apply _

theorem normal_inj : Function.Injective c.normal := by
  intro x y eq
  have h := congrArg c.change.linear eq
  rw [c.normal_flat,c.normal_flat] at h
  exact Subtype.ext (congrArg Prod.fst h)

theorem normal_pair (x y : c.Wᗮ) : pair (c.normal x) (c.normal y) = ⟪x,y⟫ := by
  rw [←c.change.preserves,c.normal_flat,c.normal_flat]
  simp [horizontal_apply,pair]

theorem normal_perp (x : c.Wᗮ) : perp (hull K) (c.normal x) := by
  intro v hv
  have on_plane : c.change.linear v ∈ plane c.W := by
    rw [←c.flat,c.change.mem_image]
    exact hv
  rw [←c.change.preserves,c.normal_flat]
  exact perp_horizontal x.property _ on_plane

theorem normal_all {u : Space E} (h : perp (hull K) u) : ∃ x, c.normal x = u := by
  have hp : perp (plane c.W) (c.change.linear u) := by
    rw [←c.flat]
    rintro _ ⟨v,hv,rfl⟩
    change pair (c.change.linear u) (c.change.linear v) = 0
    rw [c.change.preserves,h v hv]
  obtain ⟨x,hx⟩ := horizontal_of_perp hp
  exact ⟨x,c.change.linear.injective ((c.normal_flat x).trans hx)⟩

variable [FiniteDimensional ℝ E]

theorem split (u : Space E) : ∃ v ∈ hull K, ∃ x : c.Wᗮ, u = v + c.normal x := by
  let z := (c.change.linear u).1
  let x : c.Wᗮ := ⟨z - c.W.starProjection z,Submodule.sub_starProjection_mem_orthogonal z⟩
  refine ⟨u-c.normal x,?_,x,(sub_add_cancel _ _).symm⟩
  rw [←c.change.mem_image,c.flat,map_sub,c.normal_flat]
  change z - (z - c.W.starProjection z) ∈ c.W
  rw [sub_sub_cancel]
  exact c.W.starProjection_apply_mem _

theorem rank_normal : Module.finrank ℝ c.Wᗮ =
    Module.finrank ℝ E - (Module.finrank ℝ (hull K) - 2) := by
  have eq := c.W.finrank_add_finrank_orthogonal
  rw [c.rank]
  omega

end Chart

end CutOverlaps.Lorentz
end

/-! An ambient map preserving K has an actual orthogonal action
on the Euclidean normal space. Its restriction and that action
determine the entire lift. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Chart

variable [FiniteDimensional ℝ E] {K : Set E} (c : Chart K)
    (F : Lift E) (inv : F.forward K)

include inv in
theorem normal_invariant (x : c.Wᗮ) : ∃ y : c.Wᗮ, c.normal y = F.linear (c.normal x) := by
  apply c.normal_all
  intro u hu
  have h : u ∈ F.image (hull K) := by rw [F.span_onto inv]; exact hu
  obtain ⟨v,hv,rfl⟩ := h
  change pair (F.linear (c.normal x)) (F.linear v) = 0
  rw [F.preserves]
  exact c.normal_perp x v hv

def normalMap : c.Wᗮ →ₗ[ℝ] c.Wᗮ where
  toFun x := (c.normal_invariant F inv x).choose
  map_add' := by
    intro x y
    apply c.normal_inj
    rw [(c.normal_invariant F inv (x+y)).choose_spec,map_add,map_add,map_add,
      (c.normal_invariant F inv x).choose_spec,(c.normal_invariant F inv y).choose_spec]
  map_smul' := by
    intro a x
    apply c.normal_inj
    rw [(c.normal_invariant F inv (a • x)).choose_spec,RingHom.id_apply,
      map_smul,map_smul,map_smul,(c.normal_invariant F inv x).choose_spec]

theorem normal_apply (x : c.Wᗮ) :
    c.normal (c.normalMap F inv x) = F.linear (c.normal x) :=
  (c.normal_invariant F inv x).choose_spec

def normalIsometry : c.Wᗮ →ₗᵢ[ℝ] c.Wᗮ where
  toLinearMap := c.normalMap F inv
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖c.normalMap F inv x‖ ^ 2 = _
    rw [←real_inner_self_eq_norm_sq,←c.normal_pair,c.normal_apply,F.preserves,
      c.normal_pair,real_inner_self_eq_norm_sq]

def normalFactor : c.Wᗮ ≃ₗᵢ[ℝ] c.Wᗮ :=
  LinearIsometryEquiv.ofSurjective (c.normalIsometry F inv)
    (LinearMap.surjective_of_injective (f := c.normalMap F inv) (c.normalIsometry F inv).injective)

theorem intertwine (x : c.Wᗮ) :
    c.normal (c.normalFactor F inv x) = F.linear (c.normal x) :=
  c.normal_apply F inv x

theorem determine {G : Lift E} (rich : Rich K)
    (restricted : EqOn F.act G.act (sphere (hull K)))
    (normal : ∀ x, F.linear (c.normal x) = G.linear (c.normal x)) :
    F = G := by
  apply Lift.ext
  intro u
  obtain ⟨v,hv,x,rfl⟩ := c.split u
  rw [map_add,map_add,normal,((F.lift_iff G rich).mp restricted) hv]

theorem split_iff (G : Lift E) (hg : G.forward K) (rich : Rich K) :
    F = G ↔ EqOn F.act G.act (sphere (hull K)) ∧
      c.normalFactor F inv = c.normalFactor G hg := by
  constructor
  · rintro rfl
    exact ⟨Set.eqOn_refl _ _,rfl⟩
  rintro ⟨eq,v⟩
  apply c.determine F rich eq
  intro x
  rw [←c.intertwine F inv,←c.intertwine G hg,v]

end Chart

end CutOverlaps.Lorentz
end

/-! The full word, its restriction to the generalized sphere and
the normal action all use the same order of composition as the
polynomial fibre estimates. Colliding spellings are allowed. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Small

variable {A : Type*} {K : Set E} (f : A → Lift E) (inv : ∀ i, (f i).forward K)

def product : List A → Lift E
  | [] => 1
  | i::w => f i * product w

theorem product_act (w : List A) :
    ⇑(product f w).act = iter (fun i => (f i).act) w := by
  funext x
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [product,Lift.act_mul,ih]
    rfl

include inv in
theorem product_forward (w : List A) : (product f w).forward K := by
  induction w with
  | nil => exact fun x hx => ⟨x,hx,rfl⟩
  | cons i w ih => exact (f i).forward_mul (inv _) ih

/-- Literal restriction, with values still lying on the ambient sphere. -/
def restricted {n : ℕ} (w : Fin n → A) (x : sphere (hull K)) : Option E :=
  (product f (List.ofFn w)).act x

def full {n : ℕ} (w : Fin n → A) : Option E → Option E :=
  (product f (List.ofFn w)).act

theorem restricted_iff (rich : Rich K) {n m : ℕ} (w : Fin n → A) (v : Fin m → A) :
    restricted (K := K) f w = restricted (K := K) f v ↔
      ∀ x ∈ K, full f w (some x) = full f v (some x) := by
  unfold full
  rw [Lift.restriction_iff _ _ rich]
  exact ⟨fun h x hx => congrFun h ⟨x,hx⟩,fun h => funext fun x => h x.property⟩

namespace Chart

variable [FiniteDimensional ℝ E] (c : Chart K) {D : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] (R : c.Wᗮ ≃ₗᵢ[ℝ] D)

def rotate (i : A) : D ≃ₗᵢ[ℝ] D :=
  R.symm.trans ((c.normalFactor (f i) (inv i)).trans R)

include inv in
theorem rotate_iter (w : List A) (x : D) :
    c.normal (R.symm (iter (fun i => c.rotate f inv R i) w x)) =
      (product f w).linear (c.normal (R.symm x)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [iter,Function.comp_apply,product,Lift.linear_mul,←ih]
    change c.normal (R.symm (R (c.normalFactor (f i) (inv i)
      (R.symm (iter (fun i => c.rotate f inv R i) w x))))) = _
    rw [R.symm_apply_apply,c.intertwine]

include inv in
theorem determine_words (rich : Rich K) {n m : ℕ} (w : Fin n → A) (v : Fin m → A)
    (same : restricted (K := K) f w = restricted (K := K) f v)
    (rot : word (fun i => c.rotate f inv R i) w = word (fun i => c.rotate f inv R i) v) :
    full f w = full f v := by
  have eq : product f (List.ofFn w) = product f (List.ofFn v) := by
    apply c.determine _ rich
    · exact fun _ hx => congrFun same ⟨_,hx⟩
    intro x
    obtain ⟨y,rfl⟩ := R.symm.surjective x
    rw [←c.rotate_iter f inv R,←c.rotate_iter f inv R]
    exact congrArg (fun t => c.normal (R.symm t)) (congrFun rot y)
  unfold full
  rw [eq]

end Chart

end CutOverlaps.Lorentz
end

/-! At codimensions zero, one and two the extra multiplicity in the
ambient product is bounded by one, two and a polynomial, respectively.
There is no extra hypothesis that the two actions determine the map. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Module MobiusOverlaps.Small

variable [FiniteDimensional ℝ E] {A : Type*} {K : Set E}
    (f : A → Lift E) (inv : ∀ i, (f i).forward K)
    (rich : Rich K) (n : ℕ) (base : sphere (hull K) → Option E)

/-- Cardinality of the set of distinct ambient maps with a given restriction. -/
def fibre (n : ℕ) (base : sphere (hull K) → Option E) :=
  (full f '' {w : Fin n → A | restricted (K := K) f w = base}).ncard

def dimension (K : Set E) := finrank ℝ (hull K) - 2

def codimension (K : Set E) := finrank ℝ E - dimension K

include rich in
theorem dimension_range : 1 ≤ dimension K ∧ dimension K ≤ finrank ℝ E := by
  obtain ⟨c⟩ := Chart.exists_of_rich rich
  rw [dimension,c.rank,Nat.add_sub_cancel]
  exact ⟨c.rank_pos rich,Submodule.finrank_le _⟩

include rich in
theorem no_normal (cod : codimension K = 0) {m : ℕ} (w : Fin n → A) (v : Fin m → A)
    (same : restricted (K := K) f w = restricted (K := K) f v) :
    full f w = full f v := by
  obtain ⟨c⟩ := Chart.exists_of_rich rich
  have rank : finrank ℝ c.Wᗮ = 0 := c.rank_normal.trans cod
  haveI : Subsingleton c.Wᗮ := finrank_zero_iff.mp rank
  have eq : product f (List.ofFn w) = product f (List.ofFn v) := by
    refine c.determine _ rich (fun _ hx => congrFun same ⟨_,hx⟩) ?_
    intro x
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]
  unfold full
  rw [eq]

include rich in
theorem fibre_zero (cod : codimension K = 0) : fibre f n base ≤ 1 := by
  have h := coded_fibre (fun w : Fin n → A => full f w)
    (fun w => restricted (K := K) f w) (fun _ => ())
    (fun w v e _ => no_normal f rich n cod w v e) base
  simpa only [Fintype.card_unit] using h

include rich inv in
theorem fibre_line (cod : codimension K = 1) : fibre f n base ≤ 2 := by
  obtain ⟨c⟩ := Chart.exists_of_rich rich
  have rank : finrank ℝ c.Wᗮ = finrank ℝ ℝ :=
    (c.rank_normal.trans cod).trans (finrank_self ℝ).symm
  let R := ((stdOrthonormalBasis ℝ c.Wᗮ).reindex (finCongr rank)).repr.trans
    (stdOrthonormalBasis ℝ ℝ).repr.symm
  exact line_fibre (c.rotate f inv R) (fun w : Fin n → A => full f w)
    (fun w => restricted (K := K) f w) (c.determine_words f inv R rich) base

include rich inv in
theorem fibre_plane [Fintype A] (cod : codimension K = 2) :
    fibre f n base ≤ budget (Fintype.card A) n := by
  obtain ⟨c⟩ := Chart.exists_of_rich rich
  have rank : finrank ℝ c.Wᗮ = 2 := c.rank_normal.trans cod
  let R := ((stdOrthonormalBasis ℝ c.Wᗮ).reindex (finCongr rank)).repr.trans
    Complex.orthonormalBasisOneI.repr.symm
  exact plane_fibre (c.rotate f inv R) (fun w : Fin n → A => full f w)
    (fun w => restricted (K := K) f w) (c.determine_words f inv R rich) base

include rich inv in
theorem polynomial_fibre [Fintype A] (cod : codimension K ≤ 2) :
    fibre f n base ≤ budget (Fintype.card A) n := by
  have small : 2 ≤ budget (Fintype.card A) n := by
    rw [budget]
    exact le_mul_of_one_le_right (by decide) (Nat.one_le_pow _ _ (by omega))
  rcases show codimension K = 0 ∨ codimension K = 1 ∨ codimension K = 2 by omega with
    h|h|h
  · exact (fibre_zero f rich n base h).trans ((by decide : 1 ≤ 2).trans small)
  · exact (fibre_line f inv rich n base h).trans small
  exact fibre_plane f inv rich n base h

end CutOverlaps.Lorentz
end

/-! The two product labels on the original paths. Every positive
word acts on the intrinsic sphere by a bijection inherited from
the ambient action. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts
open scoped Classical
variable [FiniteDimensional ℝ E] {A : Type*} {K : Set E}
    (f : A → Lift E) (inv : ∀ i, (f i).forward K)

def ambient (i : A) : Function.End (Option E) := fun z => (f i).act z

def intrinsic (i : A) : Function.End (sphere (hull K)) :=
  fun x => ⟨(f i).act x,by
    have h := ((f i).mem_sphere _ _).mpr x.property
    rwa [(f i).span_onto (inv i)] at h⟩

omit [FiniteDimensional ℝ E] in
theorem product_append (v w : List A) : product f (v ++ w) = product f v * product f w := by
  induction v with
  | nil => simp [product]
  | cons i v ih => rw [List.cons_append,product,ih,product,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem product_path (n : ℕ) (x : Path A) :
    product f (List.ofFn (block 0 n x)) = multiply f n x := by
  induction n with
  | zero => simp [product,multiply]
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,product_append,product,product,mul_one]
    have last : block 0 (n+1) x (Fin.last n) = x n := by simp [block]
    rw [last,multiply,←ih]
    rfl

omit [FiniteDimensional ℝ E] in
theorem ambient_read (n : ℕ) (x : Path A) (z : Option E) :
    multiply (ambient f) n x z = (multiply f n x).act z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change multiply (ambient f) n x ((f (x n)).act z) = _
    rw [ih,show multiply f (n+1) x = multiply f n x * f (x n) from rfl,Lift.act_mul]

theorem intrinsic_read (n : ℕ) (x : Path A) (z : sphere (hull K)) :
    (multiply (intrinsic f inv) n x z).val = (multiply f n x).act z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change (multiply (intrinsic f inv) n x (intrinsic f inv (x n) z)).val = _
    rw [ih,show multiply f (n+1) x = multiply f n x * f (x n) from rfl,Lift.act_mul]
    rfl

omit [FiniteDimensional ℝ E] in
theorem ambient_word (n : ℕ) (x : Path A) : multiply (ambient f) n x =
    full f (block 0 n x) := by
  funext z
  rw [ambient_read,full,product_path]

theorem intrinsic_word (n : ℕ) (x : Path A) :
    (fun z => (multiply (intrinsic f inv) n x z).val) =
      restricted (K := K) f (block 0 n x) := by
  funext z
  rw [intrinsic_read,restricted,product_path]

theorem intrinsic_eq (n : ℕ) (x y : Path A) :
    multiply (intrinsic f inv) n x = multiply (intrinsic f inv) n y ↔
    restricted (K := K) f (block 0 n x) = restricted (K := K) f (block 0 n y) := by
  rw [←intrinsic_word f inv,←intrinsic_word f inv]
  exact ⟨fun h => by rw [h],fun h => funext fun z => Subtype.ext (congrFun h z)⟩

omit [FiniteDimensional ℝ E] in
theorem ambient_eq (n : ℕ) (x y : Path A) :
    multiply (ambient f) n x = multiply (ambient f) n y ↔
    full f (block 0 n x) = full f (block 0 n y) := by
  rw [←ambient_word,←ambient_word]
  exact Iff.rfl

end CutOverlaps.Lorentz
end
