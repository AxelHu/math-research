import CutOverlaps.SmoothingBalls
import CutOverlaps.SmoothingCommutators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Trace

/-! Differences of conjugates generate all infinitesimal commutators. The closed subspace may be chosen before the motion. In particular the velocity space itself is closed under the matrix bracket. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

theorem conjugate (h : X ∈ Gauge.tangent G) {U : Turn K} (hu : U ∈ G) :
    rotate U X ∈ Gauge.tangent G := by
  intro a p l
  obtain ⟨v,k⟩ := h a p l
  exact ⟨fun i => ⟨U * (v i).val * U⁻¹,
    G.mul_mem (G.mul_mem hu (v i).property) (G.inv_mem hu)⟩, k.conjugate U⟩

def brackets (G : Subgroup (Turn K)) : Submodule ℝ (Endo K) :=
  Submodule.span ℝ {Z | ∃ X ∈ Gauge.tangent G, ∃ Y ∈ Gauge.tangent G, X*Y-Y*X = Z}

theorem scale_difference (r : ℝ) (U : Turn K) (Y : Endo K) :
    r⁻¹ • (rotate U Y - Y) =
      slope r U * Y * Rotor.matrix U⁻¹ + Y * slope r U⁻¹ := by
  unfold Speed.slope Speed.rotate
  rw [scale_left,scale_left,scale_right,sub_mul,one_mul,sub_mul,mul_sub,mul_one]
  exact (congrArg (r⁻¹ • ·) (sub_add_sub_cancel (Rotor.matrix U * Y * Rotor.matrix U⁻¹)
    (Y * Rotor.matrix U⁻¹) Y).symm).trans (smul_add _ _ _)

theorem infinitesimal {L : Submodule ℝ (Endo K)} (h : X ∈ Gauge.tangent G)
    (k : ∀ U ∈ G, rotate U Y - Y ∈ L) :
    X * Y - Y * X ∈ L := by
  obtain ⟨u,a⟩ := h (fun n => 1/((n:ℝ)+1)) (fun _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have p := tendsto_const_nhds (x:=Y) (f:=atTop (α:=ℕ))
  have l := ((a.dir.mul p).mul a.inverse.mat).add (p.mul a.inverse.dir)
  have neg : Y * -X = -(Y * X) := DFunLike.ext _ _ fun v => map_neg Y (X v)
  rw [mul_one,neg,←sub_eq_add_neg] at l
  apply L.closed_of_finiteDimensional.mem_of_tendsto l
  filter_upwards with n
  rw [←scale_difference]
  exact L.smul_mem _ (k _ (u n).property)

theorem bracket_mem (h : X ∈ Gauge.tangent G) (k : Y ∈ Gauge.tangent G) :
    X*Y-Y*X ∈ Gauge.tangent G :=
  infinitesimal h fun _ hu => (Gauge.tangent G).sub_mem (conjugate k hu) k

theorem brackets_le (G : Subgroup (Turn K)) : brackets G ≤ Gauge.tangent G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,h,_,k,rfl⟩
  exact bracket_mem h k

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! The tangent space has a description using ordinary secants, and a compact subgroup and its identity component have the same tangent space. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

theorem unit_direction {r : ℝ} (p : 0 < r) (V : Turn K) :
    ‖Speed.slope r V‖⁻¹ • Speed.slope r V = Rotor.direction V := by
  change ‖r⁻¹ • (Rotor.matrix V - (1 : Endo K))‖⁻¹ •
    (r⁻¹ • (Rotor.matrix V - (1 : Endo K))) =
      (dist (Rotor.matrix V) (1 : Endo K))⁻¹ • (Rotor.matrix V - (1 : Endo K))
  rw [dist_eq_norm,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ (inv_ne_zero p.ne'),mul_one]

theorem secants (h : X ∈ Gauge.tangent G) (ne : X ≠ 0) :
    ∃ u : ℕ → G, (∀ i, 0 < Rotor.step (u i).val) ∧
      Tendsto (fun i => Rotor.step (u i).val) atTop (𝓝 0) ∧
      Tendsto (fun i => Rotor.direction (u i).val) atTop (𝓝 (‖X‖⁻¹ • X)) := by
  let r := fun i : ℕ => 1/((i:ℝ)+1)
  have p (i : ℕ) : 0 < r i := by unfold r; positivity
  obtain ⟨u,k⟩ := h r p tendsto_one_div_add_atTop_nhds_zero_nat
  have nz := k.dir.eventually (isOpen_ne.mem_nhds ne)
  obtain ⟨m,nz⟩ := eventually_atTop.mp nz
  have shift : Tendsto (fun i => i+m) atTop atTop := tendsto_add_atTop_nat m
  refine ⟨fun i => u (i+m),fun i => ?_,?_,?_⟩
  · refine lt_of_le_of_ne (step_nn _) (Ne.symm ?_)
    intro z
    apply nz (i+m) (Nat.le_add_left _ _)
    rw [step_eq.mp z]
    change (r (i+m))⁻¹ • ((1 : Endo K)-1) = 0
    rw [sub_self,smul_zero]
  · exact (tendsto_iff_dist_tendsto_zero.mp k.base).comp shift
  · have d := (k.dir.norm.inv₀ (norm_ne_zero_iff.mpr ne)).smul k.dir
    exact (d.congr (fun j => unit_direction (p j) (u j).val)).comp shift

theorem monotone (h : H ≤ G) : Gauge.tangent H ≤ Gauge.tangent G := by
  intro X hx r p l
  obtain ⟨v,k⟩ := hx r p l
  exact ⟨fun i => ⟨(v i).val,h (v i).property⟩,k⟩

theorem component_eq (G : Subgroup (Turn K)) [CompactSpace G] :
    Gauge.tangent (component G) = Gauge.tangent G := by
  apply le_antisymm (monotone (CompactTurn.within G))
  intro X hx
  by_cases ne : X = 0
  · exact ne.symm ▸ (Gauge.tangent (component G)).zero_mem
  obtain ⟨u,p,l,d⟩ := secants hx ne
  let Y := ‖X‖⁻¹ • X
  have norm : ‖Y‖ = 1 := tendsto_nhds_unique d.norm
    (tendsto_const_nhds.congr fun i => (direction_norm (p i)).symm)
  have k : (2:ℝ)⁻¹ • Y ∈ Gauge.tangent (component G) := by
    intro a pa la
    choose v mem approx using fun i => (CompactTurn.reach p l d) (a i / 2) (half_pos (pa i)).le
    have near (i : ℕ) := Speed.near_half (pa i) norm (approx i)
    refine ⟨fun i => ⟨v i,mem i⟩,?_,?_⟩
    · exact tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun i => (near i).1) la)
    have s := la.div_const 4
    rw [zero_div] at s
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (near i).2) s)
  have e := (Gauge.tangent (component G)).smul_mem ‖X‖
    ((Gauge.tangent (component G)).smul_mem (2:ℝ) k)
  rwa [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),show Y = ‖X‖⁻¹ • X from rfl,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr ne)] at e

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! A positive trace pairing on the space of velocities. The inverse of an orthogonal motion differentiates to its negative, so the pairing is the ordinary sum of squared column lengths on the diagonal. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

def tr : Endo K →ₗ[ℝ] ℝ where
  toFun T := LinearMap.trace ℝ (Space K) T.toLinearMap
  map_add' S T := map_add (LinearMap.trace ℝ (Space K)) S.toLinearMap T.toLinearMap
  map_smul' r S := map_smul (LinearMap.trace ℝ (Space K)) r S.toLinearMap

theorem cyclic (X Y : Endo K) : tr (X*Y) = tr (Y*X) :=
  LinearMap.trace_mul_comm ℝ X.toLinearMap Y.toLinearMap

theorem tr_cont : Continuous (tr (K:=K)) :=
  (tr (K:=K)).continuous_of_finiteDimensional

theorem slope_pair (U : Turn K) (r : ℝ) (x y : Space K) :
    ⟪slope r U x,y⟫ = ⟪x,slope r U⁻¹ y⟫ := by
  change ⟪r⁻¹ • (U x - x),y⟫ = ⟪x,r⁻¹ • ((U⁻¹) y - y)⟫
  have eq : ⟪U x,y⟫ = ⟪x,(U⁻¹) y⟫ := by
    simpa using U.inner_map_map x ((U⁻¹) y)
  rw [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,eq]

theorem skew (h : X ∈ Gauge.tangent G) (x y : Space K) :
    ⟪X x,y⟫ = -⟪x,X y⟫ := by
  change Velocity G X at h
  obtain ⟨u,hu⟩ := h (fun n => 1/((n:ℝ)+1)) (fun _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have a := (evaluate hu.dir x).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=y))
  have b := (tendsto_const_nhds (x:=x)).inner (𝕜:=ℝ) (evaluate hu.inverse.dir y)
  have eq : ⟪X x,y⟫ = ⟪x,(-X) y⟫ :=
    tendsto_nhds_unique (a.congr fun n => slope_pair (u n).val _ x y) b
  rwa [ContinuousLinearMap.neg_apply,inner_neg_right] at eq

theorem trace_square (h : X ∈ Gauge.tangent G) :
    tr (X * X) = -energy X := by
  let e := EuclideanSpace.basisFun K ℝ
  change LinearMap.trace ℝ (Space K) (X * X).toLinearMap = -∑ i, ‖X (e i)‖ ^ 2
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis,Matrix.trace,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
  change ⟪e i,X (X (e i))⟫ = _
  rw [←real_inner_self_eq_norm_sq,skew h,neg_neg]

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! Conjugation differences are velocities in the actual commutator subgroup. The bracket span lies between them and their infinitesimal version. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

open scoped commutatorElement

def displacements (G : Subgroup (Turn K)) :=
  Submodule.span ℝ {Z | ∃ U ∈ component G, ∃ X ∈ Gauge.tangent G, Speed.rotate U X - X = Z}

theorem differences [CompactSpace G] (h : X ∈ Gauge.tangent G)
    (U : Turn K) (u : U ∈ component G) :
    Speed.rotate U X - X ∈ Gauge.tangent ⁅component G,component G⁆ := by
  rw [←Infinitesimal.component_eq G] at h
  rw [sub_eq_add_neg]
  intro a p l
  obtain ⟨v,k⟩ := h a p l
  refine ⟨fun i => ⟨⁅U,(v i).val⁆, Subgroup.commutator_mem_commutator u (v i).property⟩,?_⟩
  exact (k.conjugate U).mul k.inverse

theorem brackets_displacements (G : Subgroup (Turn K)) [CompactSpace G] :
    brackets G ≤ displacements G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X,h,Y,k,rfl⟩
  have hx : X ∈ Gauge.tangent (component G) := Infinitesimal.component_eq G ▸ h
  exact infinitesimal hx (fun U hu => Submodule.subset_span ⟨U,hu,Y,k,rfl⟩)

theorem displacements_derived (G : Subgroup (Turn K)) [CompactSpace G] :
    displacements G ≤ Gauge.tangent ⁅component G,component G⁆ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨U,u,X,h,rfl⟩
  exact differences h U u

theorem brackets_mono (h : H ≤ G) : brackets H ≤ brackets G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X,hx,Y,hy,rfl⟩
  exact Submodule.subset_span ⟨X,monotone h hx,Y,monotone h hy,rfl⟩

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! A local test for the centre. If a secant of a conjugacy orbit commutes with its starting matrix, then after multiplication by the moving rotation its trace pairing with the secant vanishes. No choice of a logarithm is needed. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

theorem pairing_identity (Y Z X : Endo K) :
    tr ((X*Y-Y*X)*Z) = tr (X*(Y*Z-Z*Y)) := by
  rw [sub_mul,mul_sub,map_sub,map_sub,←mul_assoc,←mul_assoc,
    cyclic (Y*X) Z,←mul_assoc,cyclic (Z*Y) X,←mul_assoc X Z]

theorem motion (U : Turn K) (X : Endo K) :
    (Speed.rotate U X - X) * Rotor.matrix U = Rotor.matrix U * X - X * Rotor.matrix U := by
  have id : Rotor.matrix U⁻¹ * Rotor.matrix U = 1 :=
    congrArg Rotor.matrix (inv_mul_cancel U)
  unfold Speed.rotate
  rw [sub_mul,mul_assoc _ (Rotor.matrix U⁻¹),id,mul_one]

theorem null_trace (U : Turn K) (a : ℝ)
    (eq : Y = a • (Speed.rotate U X - X)) (central : X * Y = Y * X) :
    tr (Y * (Y * Rotor.matrix U)) = 0 := by
  have h : Y * Rotor.matrix U = a • (Rotor.matrix U * X - X * Rotor.matrix U) := by
    rw [eq,scale_left,motion]
  have e := pairing_identity X (Rotor.matrix U) Y
  rw [central,sub_self,zero_mul,map_zero] at e
  have neg (W : Endo K) : Y * -W = -(Y * W) := DFunLike.ext _ _ fun v => map_neg Y (W v)
  rw [h,scale_right,←neg_sub,neg,map_smul,map_neg,←e,neg_zero,smul_zero]

theorem neighbourhood (G : Subgroup (Turn K)) :
    ∃ r > (0:ℝ), ∀ U ∈ G, dist U 1 < r → ∀ Y ∈ Gauge.tangent G,
      tr (Y * (Y * Rotor.matrix U)) = 0 → Y = 0 := by
  by_contra! bad
  choose U hu small Y hy eq ne using fun i : ℕ =>
    bad (1/((i:ℝ)+1)) (by positivity)
  have lim : Tendsto U atTop (𝓝 1) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (small i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  let D (i : ℕ) := ‖Y i‖⁻¹ • Y i
  have unit (i : ℕ) : ‖D i‖ = 1 := by
    unfold D
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y i‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ne i))]
  have bound (i : ℕ) : D i ∈ closedBall (0:Endo K) 1 := by
    rw [mem_closedBall,dist_zero_right,unit]
  obtain ⟨Z,_,b,inc,sub⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  have hz : Z ∈ Gauge.tangent G := by
    refine (Gauge.tangent G).closed_of_finiteDimensional.mem_of_tendsto sub ?_
    filter_upwards with i
    exact (Gauge.tangent G).smul_mem _ (hy (b i))
  have mat : Tendsto (fun i => Rotor.matrix (U (b i))) atTop (𝓝 (1:Endo K)) :=
    ((matrix_isometry (K:=K)).continuous.tendsto _).comp (lim.comp inc.tendsto_atTop)
  have test := (tr_cont.tendsto _).comp (sub.mul (sub.mul mat))
  have zero : tr (Z * (Z * (1:Endo K))) = 0 := by
    refine tendsto_nhds_unique test (tendsto_const_nhds.congr ?_)
    intro i
    change 0 = tr (D (b i) * (D (b i) * Rotor.matrix (U (b i))))
    unfold D
    rw [scale_left,scale_left,scale_right,map_smul,map_smul,eq,smul_zero,smul_zero]
  rw [mul_one,trace_square hz,neg_eq_zero] at zero
  have norm : ‖Z‖ = 1 := tendsto_nhds_unique sub.norm
    (tendsto_const_nhds.congr (fun i => (unit (b i)).symm))
  rw [energy_zero zero,norm_zero] at norm
  exact zero_ne_one norm

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! Along a connected matrix group a tangent vector commutes with all tangent vectors exactly when all conjugations fix it. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

def central (G : Subgroup (Turn K)) (X : Endo K) :=
  ∀ Y ∈ Gauge.tangent G, X * Y = Y * X

theorem rotate_prod (U V : Turn K) (X : Endo K) :
    Speed.rotate (U * V) X = Speed.rotate U (Speed.rotate V X) := by
  unfold Speed.rotate
  rw [mul_inv_rev]
  change Rotor.matrix U * Rotor.matrix V * X * (Rotor.matrix V⁻¹ * Rotor.matrix U⁻¹) = _
  simp only [mul_assoc]

theorem fixed (conn : IsPreconnected (G : Set (Turn K)))
    (h : X ∈ Gauge.tangent G) (c : central G X) (U : Turn K) (hu : U ∈ G) :
    Speed.rotate U X = X := by
  obtain ⟨r,p,gap⟩ := neighbourhood G
  have localize (V : Turn K) (v : V ∈ G) (small : dist V 1 < r) :
      Speed.rotate V X = X := by
    apply sub_eq_zero.mp
    have mem := (Gauge.tangent G).sub_mem (conjugate h v) h
    exact gap V v small _ mem (null_trace V 1 (one_smul ℝ _).symm (c _ mem))
  have eq := Center.local_global conn (fun W => Speed.rotate W X) p
    (fun V v s W _ => (rotate_prod W V X).trans (congrArg (Speed.rotate W) (localize V v s))) hu
  refine eq.trans ?_
  change Speed.rotate 1 X = X
  unfold Speed.rotate
  rw [inv_one]
  change (1:Endo K) * X * 1 = _
  rw [one_mul,mul_one]

theorem central_of_fixed (f : ∀ U ∈ G, Speed.rotate U X = X) :
    central G X := by
  intro Y h
  have k : Y * X - X * Y ∈ (⊥ : Submodule ℝ (Endo K)) :=
    infinitesimal h (fun U hu => by rw [f U hu,sub_self]; exact Submodule.zero_mem _)
  exact (sub_eq_zero.mp (show Y * X - X * Y = 0 from k)).symm

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! Taking suitable powers lifts a nonzero central velocity to a nonidentity central element as close to the identity as prescribed. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

theorem tiny_centre [CompactSpace G] {t : ℝ}
    (h : X ∈ Gauge.tangent G) (ne : X ≠ 0)
    (hold : ∀ U ∈ G, Speed.rotate U X = X) (pt : 0 < t) (lt : t < 1) :
    ∃ V ∈ G, Center.central G V ∧ dist V 1 ≤ t ∧ V ≠ 1 := by
  obtain ⟨u,p,l,d⟩ := secants h ne
  have unit : ‖‖X‖⁻¹ • X‖ = 1 := tendsto_nhds_unique d.norm
    (tendsto_const_nhds.congr fun i => (direction_norm (p i)).symm)
  have invariant (W : Turn K) (hw : W ∈ G) :
      Speed.rotate W (‖X‖⁻¹ • X) = ‖X‖⁻¹ • X := by
    have eq := hold W hw
    unfold Speed.rotate at eq ⊢
    rw [scale_right,scale_left,eq]
  let j (i : ℕ) := Rotor.count t (u i).val
  obtain ⟨V,b,mono,conv⟩ := CompactSpace.tendsto_subseq (fun i => u i ^ j i)
  have vl : Tendsto (fun i => (u (b i)).val ^ j (b i)) atTop (𝓝 V.val) :=
    (continuous_subtype_val.tendsto _).comp conv
  have dt := (CompactTurn.times (u:=u) p l pt.le).comp mono.tendsto_atTop
  have dir := d.comp mono.tendsto_atTop
  have c := central_power (u:=u ∘ b) (j:=j ∘ b) (fun i => p (b i)) dir invariant dt vl
  refine ⟨V.val,V.property,c,?_,?_⟩
  · exact le_of_tendsto_of_tendsto' ((continuous_step.tendsto _).comp vl) dt
      (fun i => step_pow _ _)
  intro eq
  rw [eq] at vl
  exact nonzero_power (u:=u ∘ b) (j:=j ∘ b) (fun i => p (b i)) dir unit pt lt dt vl

theorem no_central_velocity [CompactSpace G] (conn : IsPreconnected (G : Set (Turn K)))
    (discrete : ∃ δ > (0:ℝ), ∀ V ∈ G, Center.central G V → dist V 1 < δ → V = 1)
    (h : X ∈ Gauge.tangent G) (c : central G X) : X = 0 := by
  by_contra ne
  obtain ⟨δ,p,r⟩ := discrete
  obtain ⟨t,pt,lt⟩ := exists_between (lt_min p zero_lt_one)
  obtain ⟨V,m,k,b,n⟩ := tiny_centre h ne (fixed conn h c) pt (lt_min_iff.mp lt).2
  exact n (r V m k (b.trans_lt (lt_min_iff.mp lt).1))

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! Negative trace is the Frobenius pairing on the velocity space. It separates every subspace and gives a central complement to the bracket span. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

def pair (L : Submodule ℝ (Endo K)) : Endo K →ₗ[ℝ] (L →ₗ[ℝ] ℝ) where
  toFun X := {
    toFun := fun Y => tr (X * Y.val)
    map_add' := by
      intro Y Z
      change tr (X * (Y.val + Z.val)) = _
      rw [mul_add,map_add]
    map_smul' := by
      intro r Y
      change tr (X * (r • Y.val)) = r • tr (X * Y.val)
      rw [scale_right,map_smul] }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro Z
    change tr ((X+Y)*Z.val) = tr (X*Z.val) + tr (Y*Z.val)
    rw [add_mul,map_add]
  map_smul' := by
    intro r X
    apply LinearMap.ext
    intro Z
    change tr ((r • X)*Z.val) = r • tr (X * Z.val)
    rw [scale_left,map_smul]

theorem definite (h : X ∈ Gauge.tangent G) (eq : tr (X*X) = 0) : X = 0 := by
  rw [trace_square h,neg_eq_zero] at eq
  exact energy_zero eq

private theorem onto_dual {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ)) (nondeg : ∀ v : V, T v = 0 → v = 0) :
    Function.Surjective T :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=T) (Module.finrank_linearMap_self ℝ ℝ V).symm).mp
    ((LinearMap.ker_eq_bot (f:=T)).mp ((LinearMap.ker_eq_bot' (f:=T)).mpr nondeg))

set_option synthInstance.maxHeartbeats 120000

theorem realize {L : Submodule ℝ (Endo K)} (h : L ≤ Gauge.tangent G) (X : Endo K) :
    ∃ Y ∈ L, ∀ Z ∈ L, tr ((X-Y)*Z) = 0 := by
  let T := (pair L).comp L.subtype
  have sur : Function.Surjective T := by
    refine onto_dual (V:=L) T ?_
    intro Y hy
    apply Subtype.ext
    exact definite (h Y.property) (DFunLike.congr_fun hy Y)
  obtain ⟨Y,eq⟩ := sur (pair L X)
  refine ⟨Y.val,Y.property,fun Z hz => ?_⟩
  rw [sub_mul,map_sub,sub_eq_zero]
  exact (DFunLike.congr_fun eq ⟨Z,hz⟩).symm

def traceAgainst (X : Endo K) : Endo K →ₗ[ℝ] ℝ where
  toFun Z := tr (X * Z)
  map_add' := by intros; rw [mul_add,map_add]
  map_smul' := by intros; rw [scale_right,map_smul]; rfl

theorem central_iff (h : X ∈ Gauge.tangent G) :
    central G X ↔ ∀ Y ∈ brackets G, tr (X * Y) = 0 := by
  constructor
  · intro f
    have l : brackets G ≤ LinearMap.ker (traceAgainst X) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨Y,hy,Z,_,rfl⟩
      change tr (X*(Y*Z-Z*Y)) = 0
      rw [←pairing_identity,f Y hy,sub_self,zero_mul,map_zero]
    exact fun _ hy => l hy
  intro f Y hy
  apply sub_eq_zero.mp
  have k := bracket_mem h hy
  refine definite k ?_
  rw [pairing_identity]
  exact f _ (Submodule.subset_span ⟨Y,hy,_,k,rfl⟩)

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! The centre is the orthogonal complement of the bracket space inside the velocity space. The tangent space of the actual derived subgroup has three equivalent descriptions and is perfect. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

open scoped commutatorElement

/-- Decompose a velocity into a sum of a central velocity and a linear
combination of commutators. The choice of the two summands is unique. -/
theorem decomposition (h : X ∈ Gauge.tangent G) :
    ∃! Y ∈ brackets G, central G (X-Y) := by
  obtain ⟨Y,k,orth⟩ := realize (brackets_le G) X
  have hy := (Gauge.tangent G).sub_mem h (brackets_le G k)
  refine ⟨Y,⟨k,(central_iff hy).mpr orth⟩,?_⟩
  rintro Z ⟨z,c⟩
  have hz := (Gauge.tangent G).sub_mem h (brackets_le G z)
  have w := (brackets G).sub_mem z k
  have b := (central_iff hz).mp c _ w
  apply sub_eq_zero.mp
  apply definite (brackets_le G w)
  calc
    _ = tr (((X-Y)-(X-Z)) * (Z-Y)) := by rw [show (X-Y)-(X-Z) = Z-Y by abel]
    _ = 0 := by rw [sub_mul,map_sub,orth _ w,b,sub_zero]

theorem perfect [CompactSpace G] (conn : IsPreconnected (G : Set (Turn K)))
    (discrete : ∃ δ > (0:ℝ), ∀ V ∈ G, Center.central G V → dist V 1 < δ → V = 1) :
    brackets G = Gauge.tangent G := by
  apply le_antisymm (brackets_le G)
  intro X h
  obtain ⟨Y,⟨k,c⟩,_⟩ := decomposition h
  have hxy := (Gauge.tangent G).sub_mem h (brackets_le G k)
  exact (sub_eq_zero.mp (no_central_velocity conn discrete hxy c)).symm ▸ k

/-- The Lie bracket of the original velocity space, the span of its
displacements under the identity component and the velocities of the
algebraic derived group agree. This common space is perfect. -/
theorem identities (G : Subgroup (Turn K)) [CompactSpace G] :
    let H := ⁅component G,component G⁆
    brackets G = displacements G ∧ displacements G = Gauge.tangent H ∧
      brackets H = Gauge.tangent H := by
  let H := ⁅component G,component G⁆
  have h : brackets H = Gauge.tangent H := by
    unfold H
    rw [←Derived.exact_derived G]
    letI : CompactSpace (derived G) :=
      isCompact_iff_compactSpace.mp (derived_closed G).isCompact
    exact perfect (derived_connected G) (Center.discrete G)
  have inc : H ≤ G := (Subgroup.commutator_le_self _).trans (CompactTurn.within G)
  have lower : Gauge.tangent H ≤ brackets G := h.ge.trans (brackets_mono inc)
  exact ⟨le_antisymm (brackets_displacements G) ((displacements_derived G).trans lower),
    le_antisymm (displacements_derived G) (lower.trans (brackets_displacements G)),h⟩

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end
