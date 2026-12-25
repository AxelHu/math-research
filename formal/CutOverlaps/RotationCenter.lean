import CutOverlaps.RotationCompactGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.LocallyConstant.Basic

/-! The action on complex-valued real linear forms is a faithful
finite-dimensional complex representation of the rotation group. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Center
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

abbrev Fiber (K : Type*) [Fintype K] := Space K →L[ℝ] ℂ

scoped instance tower : IsScalarTower ℝ ℂ (Fiber K) where
  smul_assoc a b f := by
    apply ContinuousLinearMap.ext
    intro x
    exact smul_assoc a b (f x)

scoped instance finite : FiniteDimensional ℂ (Fiber K) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ _

def rep (U : Turn K) : Fiber K →L[ℂ] Fiber K where
  toFun f := f.comp (matrix U⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((ContinuousLinearMap.compL ℝ (Space K) (Space K) ℂ).flip (matrix U⁻¹)).continuous

theorem rep_mul (U W : Turn K) : rep (U*W) = (rep U).comp (rep W) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ContinuousLinearMap.ext
  intro x
  change f ((U*W)⁻¹ x) = f (W⁻¹ (U⁻¹ x))
  rw [mul_inv_rev]
  rfl

theorem rep_one : rep (1 : Turn K) = ContinuousLinearMap.id ℂ _ := by
  rfl

theorem rep_diff (U W : Turn K) (f : Fiber K) :
    ‖rep U f - rep W f‖ ≤ dist U W * ‖f‖ := by
  have eq : rep U f - rep W f = f.comp (matrix U⁻¹ - matrix W⁻¹) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (map_sub f (U⁻¹ x) (W⁻¹ x)).symm
  rw [eq,mul_comm,← CompactTurn.inverse U W,dist_gap,Rotor.gap,dist_eq_norm]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem rep_cont : Continuous (rep (K := K)) := by
  refine (show LipschitzWith 1 (rep (K:=K)) from LipschitzWith.of_dist_le_mul ?_).continuous
  intro U W
  rw [NNReal.coe_one,one_mul,dist_eq_norm]
  exact ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun f => rep_diff U W f

theorem rep_norm (U : Turn K) (f : Fiber K) : ‖rep U f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.opNorm_comp_le f (matrix U⁻¹)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (matrix_norm U⁻¹))

theorem faithful (h : ∀ f, rep U f = f) : U = 1 := by
  suffices U⁻¹ = 1 by exact inv_eq_one.mp this
  apply DFunLike.ext
  intro x
  let z := U⁻¹ x - x
  let f : Fiber K := Complex.ofRealCLM.comp (innerSL ℝ z)
  have zero : f z = 0 := by
    have eq : f (U⁻¹ x) = f x := congrArg (fun g : Fiber K => g x) (h f)
    rw [show z = U⁻¹ x - x from rfl,map_sub,eq,sub_self]
  have eq : ⟪z,z⟫ = 0 := Complex.ofReal_eq_zero.mp zero
  exact sub_eq_zero.mp (inner_self_eq_zero.mp eq)

end Center
end CutOverlaps.Dictionary.MetricCode
end

/-! A complex scalar character on the identity component vanishes
on its commutator subgroup and, by continuity, on the closure. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Center
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

theorem kills (F : Turn K → ℂ) (cont : Continuous F) (one : F 1 = 1)
    (mul : ∀ U ∈ component G, ∀ W ∈ component G, F (U*W) = F U * F W)
    (hu : U ∈ derived G) : F U = 1 := by
  let A := component G
  have inv (x : Turn K) (hx : x ∈ A) : F x * F x⁻¹ = 1 := by
    rw [← mul _ hx _ (A.inv_mem hx),mul_inv_cancel,one]
  let N : Subgroup (Turn K) :=
    { carrier := {x | x ∈ A ∧ F x = 1}
      one_mem' := ⟨A.one_mem,one⟩
      mul_mem' := fun {x y} a b => ⟨A.mul_mem a.1 b.1,by rw [mul _ a.1 _ b.1,a.2,b.2,one_mul]⟩
      inv_mem' := fun {x} a => ⟨A.inv_mem a.1,by
        have e := inv x a.1
        rwa [a.2,one_mul] at e⟩ }
  have sub : ⁅A,A⁆ ≤ N := by
    refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
    have both := A.mul_mem hx hy
    have more := A.mul_mem both (A.inv_mem hx)
    rw [commutatorElement_def]
    refine ⟨A.mul_mem more (A.inv_mem hy),?_⟩
    rw [mul _ more _ (A.inv_mem hy),mul _ both _ (A.inv_mem hx),mul _ hx _ hy,
      mul_right_comm (F x) (F y),inv x hx,one_mul,inv y hy]
  have keep : (↑(⁅A,A⁆ : Subgroup (Turn K)) : Set (Turn K)) ⊆ {x | F x = 1} := fun _ h => (sub h).2
  exact closure_minimal keep (isClosed_eq cont continuous_const) hu

end Center
end CutOverlaps.Dictionary.MetricCode
end

/-! A nonidentity rotation has a nontrivial complex eigenvalue.
Bounded powers rule out a nonzero fixed vector in the displacement range. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Center
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

theorem no_ladder (f : Fiber K) (h : rep U (rep U f - f) = rep U f - f) :
    rep U f - f = 0 := by
  let y := rep U f - f
  have zero : (0:ℂ) • y = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    exact zero_mul (y x)
  have more (j : ℕ) : ((j:ℂ)+1) • y = (j:ℂ) • y + y := by
    apply ContinuousLinearMap.ext
    intro x
    exact add_one_mul (j:ℂ) (y x)
  have slide (j : ℕ) : rep (U^j) f = f + (j:ℂ) • y := by
    induction j with
    | zero => simp only [pow_zero,rep_one,ContinuousLinearMap.id_apply,Nat.cast_zero,
        zero,add_zero]
    | succ j ih =>
      rw [pow_succ',rep_mul,ContinuousLinearMap.comp_apply,ih,map_add,map_smul,
        show rep U y = y from h,Nat.cast_succ,more]
      unfold y
      abel
  by_contra no
  have pos : 0 < ‖y‖ := norm_pos_iff.mpr no
  obtain ⟨j,large⟩ := exists_nat_gt ((‖f‖+‖f‖)/‖y‖)
  have cap := norm_sub_le (rep (U^j) f) f
  have le := cap.trans (add_le_add_left (rep_norm _ _) _)
  rw [slide,add_sub_cancel_left,norm_smul,Complex.norm_natCast] at le
  exact (not_lt_of_ge le) ((div_lt_iff₀ pos).mp large)

theorem some_eigen {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] (T : Module.End ℂ D) {f : D} (hf : T f ≠ f)
    (bound : ∀ w, T (T w-w) = T w-w → T w-w = 0) :
    ∃ z : ℂ, z ≠ 1 ∧ ∃ x : D, x ≠ 0 ∧ T x = z • x := by
  let R := LinearMap.range (T - LinearMap.id)
  haveI : Nontrivial R :=
    ⟨⟨⟨T f-f,⟨f,rfl⟩⟩,0,fun h => sub_ne_zero.mpr hf (congrArg Subtype.val h)⟩⟩
  have mem : ∀ v ∈ R, T v ∈ R := by
    rintro v ⟨w,rfl⟩
    exact ⟨T w,(map_sub T (T w) w).symm⟩
  let S : Module.End ℂ R := T.restrict mem
  obtain ⟨z,hz⟩ := S.exists_eigenvalue
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have live : x.val ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have eq : T x.val = z • x.val := congrArg Subtype.val hx.apply_eq_smul
  refine ⟨z,?_,x.val,live,eq⟩
  intro one
  rw [one,one_smul] at eq
  obtain ⟨w,hw⟩ := x.property
  have e : T w - w = x.val := hw
  exact live (e.symm.trans (bound w (by rw [e,eq])))

theorem moving (ne : U ≠ 1) :
    ∃ z : ℂ, z ≠ 1 ∧ ∃ f : Fiber K, f ≠ 0 ∧ rep U f = z • f := by
  obtain ⟨f,hf⟩ := not_forall.mp (mt (faithful (U := U)) ne)
  exact some_eigen (rep U).toLinearMap (f := f) hf (no_ladder (U := U))

theorem eigen_dist {z : ℂ} {f : Fiber K} (live : f ≠ 0) (eq : rep U f = z • f) :
    ‖z-1‖ ≤ dist U 1 := by
  have h := rep_diff U 1 f
  have sub : z • f - f = (z-1) • f := by
    apply ContinuousLinearMap.ext
    intro x
    exact (sub_one_mul z (f x)).symm
  rw [eq,rep_one,ContinuousLinearMap.id_apply,sub,norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr live)

end Center
end CutOverlaps.Dictionary.MetricCode
end

/-! No nontrivial rotation has all its powers in a fixed small ball.
This also controls commuting conjugates without diagonalization. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Center
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

theorem power_escape (low : ∀ n : ℕ, Rotor.step (U^n) ≤ 1/2) : U = 1 := by
  apply DFunLike.ext
  intro x
  let y := U x - x
  have approx (n : ℕ) :
      ‖(U^n) x - (x + (n:ℝ) • y)‖ ≤ (n:ℝ)*(‖y‖/2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have le := (step_eval (U^n) y).trans
        (mul_le_mul_of_nonneg_right (low n) (norm_nonneg y))
      rw [Rotor.increment,Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
      have form : (U^n) x + (U^n) (U x - x) - (x + ((n:ℝ) • y + y)) =
          ((U^n) x - (x + (n:ℝ) • y)) + ((U^n) y - y) := by unfold y;abel
      rw [form]
      exact (norm_add_le _ _).trans (add_le_add ih (by linarith only [le]))
  suffices y = 0 from sub_eq_zero.mp this
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  obtain ⟨j,hj⟩ := exists_nat_gt (4*‖x‖/‖y‖)
  have bound := norm_sub_le ((U^j) x) x
  rw [(U^j).norm_map] at bound
  have pay := norm_sub_le ((U^j) x - x) ((U^j) x - (x+(j:ℝ) • y))
  rw [show (U^j) x - x - ((U^j) x - (x+(j:ℝ) • y)) = (j:ℝ) • y by abel,
    norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at pay
  linarith only [pay,approx j,bound,(div_lt_iff₀ pos).mp hj]

theorem small_conjugate (U W : Turn K) :
    Rotor.step (W*U*W⁻¹*U⁻¹) ≤ 2*Rotor.step W := by
  have h := mul_dist (W*U) W⁻¹ (1*U) 1
  rw [one_mul,mul_one,CompactTurn.dist_one,step_inverse] at h
  have e : dist (W*U) U = Rotor.step W := by
    simpa only [one_mul] using Rotor.right U W 1
  have f : Rotor.step (W*U*W⁻¹*U⁻¹) = dist (W*U*W⁻¹) U := by
    simpa only [mul_inv_cancel] using Rotor.right U⁻¹ (W*U*W⁻¹) U
  rw [f,two_mul]
  rwa [e] at h

theorem central_small (same : Commute U (W*U*W⁻¹)) (tiny : dist W 1 < 1/4) :
    Commute U W := by
  have eq : W*U*W⁻¹*U⁻¹ = 1 := by
    apply power_escape
    intro n
    rw [same.symm.inv_right.mul_pow,inv_pow,show (W*U*W⁻¹)^n = W*U^n*W⁻¹ by
      exact (map_pow (MulAut.conj W) U n).symm]
    exact (small_conjugate _ _).trans (by rw [←CompactTurn.dist_one];linarith)
  change U*W = W*U
  have e : W*U*W⁻¹ = U := mul_inv_eq_one.mp eq
  exact (mul_inv_eq_iff_eq_mul.mp e).symm

end Center
end CutOverlaps.Dictionary.MetricCode
end

/-! A central element of the closed commutator group has
determinant one on every invariant complex eigenspace. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Center
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

theorem determinant (T : Turn K → D →L[ℂ] D)
    (cont : Continuous T) (id : T 1 = ContinuousLinearMap.id ℂ _)
    (mul : ∀ U W, T (U*W) = (T U).comp (T W)) (V : Submodule ℂ D)
    (keep : ∀ g ∈ component G, ∀ f ∈ V, T g f ∈ V)
    (hu : U ∈ derived G) {z : ℂ} (scale : ∀ f ∈ V, T U f = z • f) :
    z ^ finrank ℂ V = 1 := by
  obtain ⟨π,hπ⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let L := π.toContinuousLinearMap
  have fix (v : V) : L v = v := congrArg (fun f : V →ₗ[ℂ] V => f v) hπ
  let R := fun g => L.comp ((T g).comp V.subtypeL)
  have e (g : Turn K) (v : V) : R g v = L (T g v) := rfl
  have c : Continuous R := by unfold R; fun_prop
  have one : (R 1).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change R 1 v = v
    rw [e,id,ContinuousLinearMap.id_apply,fix]
  have product (g : Turn K) (w : Turn K) (hw : w ∈ component G) :
      (R (g*w)).toLinearMap = (R g).toLinearMap.comp (R w).toLinearMap := by
    apply LinearMap.ext
    intro v
    have vw : R w v = (⟨T w v,keep w hw _ v.property⟩ : V) :=
      fix ⟨T w v,keep w hw _ v.property⟩
    change R (g*w) v = R g (R w v)
    rw [e,mul,ContinuousLinearMap.comp_apply,vw,e]
  have here : (R U).toLinearMap = z • (LinearMap.id : V →ₗ[ℂ] V) := by
    apply LinearMap.ext
    intro v
    change R U v = z • v
    rw [e,scale _ v.property,map_smul,fix]
  have char := kills (fun g => (R g).det)
    (ContinuousLinearMap.continuous_det.comp c)
    (show (R 1).toLinearMap.det = 1 by rw [one,LinearMap.det_id])
    (fun g _ w hw => by
      change (R (g*w)).toLinearMap.det = (R g).toLinearMap.det * (R w).toLinearMap.det
      rw [product _ w hw,LinearMap.det_comp]) hu
  change (R U).toLinearMap.det = 1 at char
  rwa [here,LinearMap.det_smul,LinearMap.det_id,mul_one] at char

end Center
end CutOverlaps.Dictionary.MetricCode
end

/-! Near the identity the only central element of the ambient
connected group lying in the closed commutator subgroup is the identity. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Center
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

theorem roots (n : ℕ) : ∀ᶠ z : ℂ in 𝓝 1, ∀ j ≤ n, 0 < j → z^j = 1 → z = 1 := by
  induction n with
  | zero =>
    refine Eventually.of_forall fun z j le pos => ?_
    omega
  | succ n ih =>
    let F : ℂ → ℂ := fun z => ∑ i ∈ Finset.range (n+1), z^i
    have cont : Continuous F := by unfold F;fun_prop
    have live : F 1 ≠ 0 := by
      simp only [F,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      exact_mod_cast (Nat.succ_ne_zero n)
    filter_upwards [ih,cont.continuousAt.eventually_ne live] with z h nz
    intro j le pos eq
    rcases lt_or_eq_of_le le with lt|rfl
    · exact h j (Nat.le_of_lt_succ lt) pos eq
    have e : F z * (z-1) = 0 := (geom_sum_mul z (n+1)).trans (sub_eq_zero.mpr eq)
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)

def central (G : Subgroup (Turn K)) (U : Turn K) := ∀ W ∈ G, Commute U W

theorem eigen_order {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] (T : Turn K → D →L[ℂ] D)
    (cont : Continuous T) (id : T 1 = ContinuousLinearMap.id ℂ _)
    (mul : ∀ U W, T (U*W) = (T U).comp (T W)) (hu : U ∈ derived G) (hc : central (component G) U)
    {z : ℂ} {f : D} (nz : f ≠ 0) (eq : T U f = z • f) :
    ∃ j ≤ finrank ℂ D, 0 < j ∧ z^j = 1 := by
  let V := End.eigenspace (T U).toLinearMap z
  have mem : f ∈ V := End.mem_eigenspace_iff.mpr eq
  have keep : ∀ W ∈ component G, ∀ v ∈ V, T W v ∈ V := by
    intro W hw v hv
    have eigen : T U v = z • v := End.mem_eigenspace_iff.mp hv
    apply End.mem_eigenspace_iff.mpr
    change T U (T W v) = z • T W v
    rw [←ContinuousLinearMap.comp_apply,←mul,(hc W hw).eq,mul,
      ContinuousLinearMap.comp_apply,eigen,map_smul]
  have pos : 0 < finrank ℂ V :=
    finrank_pos_iff_exists_ne_zero.mpr ⟨⟨f,mem⟩,fun h => nz (congrArg Subtype.val h)⟩
  exact ⟨_,V.finrank_le,pos,determinant T cont id mul V keep hu
    (fun _ hv => End.mem_eigenspace_iff.mp hv)⟩

theorem separated (G : Subgroup (Turn K)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ derived G, central (component G) U → dist U 1 < ε → U = 1 := by
  obtain ⟨ε,pos,ok⟩ := Metric.eventually_nhds_iff.mp (roots (finrank ℂ (Fiber K)))
  refine ⟨ε,pos,fun U hu hc near => ?_⟩
  by_contra ne
  obtain ⟨z,nz,f,live,eq⟩ := moving ne
  obtain ⟨j,le,big,pow⟩ := eigen_order rep rep_cont rep_one rep_mul hu hc live eq
  exact nz (ok (y := z) (by rw [dist_eq_norm];exact (eigen_dist live eq).trans_lt near)
    j le big pow)

end Center
end CutOverlaps.Dictionary.MetricCode
end

/-! The closed commutator subgroup of the identity component has
discrete center. The proof uses neither a closed subgroup theorem nor
a prior identification of a Lie algebra. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Center
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

theorem local_global {Y : Type*} (conn : IsPreconnected (H : Set (Turn K)))
    (F : Turn K → Y) (pos : 0 < ε)
    (fix : ∀ g ∈ H, dist g 1 < ε → ∀ x ∈ H, F (x*g) = F x) (h : U ∈ H) :
    F U = F 1 := by
  haveI : PreconnectedSpace H := isPreconnected_iff_preconnectedSpace.mp conn
  have lc : IsLocallyConstant (fun w : H => F w.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [Metric.ball_mem_nhds x pos] with y near
    have e : dist (x.val⁻¹*y.val) 1 = dist y x := by
      simpa only [inv_mul_cancel] using Rotor.left x.val⁻¹ y.val x.val
    have same := fix _ (H.mul_mem (H.inv_mem x.property) y.property)
      (e.trans_lt (Metric.mem_ball.mp near)) _ x.property
    rwa [mul_inv_cancel_left] at same
  exact lc.apply_eq_of_preconnectedSpace ⟨U,h⟩ 1

theorem conj_mem (h : W ∈ G) (hu : U ∈ derived G) :
    W*U*W⁻¹ ∈ derived G := by
  let f : Turn K →* Turn K := (MulAut.conj W).toMonoidHom
  have cont : Continuous f := by
    change Continuous (fun Y => W*Y*W⁻¹)
    fun_prop
  exact CompactTurn.normal G f cont
    (fun _ hy => G.mul_mem (G.mul_mem h hy) (G.inv_mem h)) _ hu

theorem lift (hu : U ∈ derived G) (hc : central (derived G) U) :
    central (component G) U := by
  intro W hw
  let F := fun g => g*U*g⁻¹
  have eq : F W = F 1 := by
    refine local_global (connected G) F (by norm_num : (0:ℝ) < 1/4) ?_ hw
    intro g hg near x _
    have comm := central_small (hc _ (conj_mem (CompactTurn.within _ hg) hu)) near
    unfold F
    rw [mul_inv_rev,mul_assoc x g U,←comm.eq]
    group
  change U*W = W*U
  have here : W*U*W⁻¹ = U := by simpa [F] using eq
  exact (mul_inv_eq_iff_eq_mul.mp here).symm

theorem discrete (G : Subgroup (Turn K)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ derived G, central (derived G) U → dist U 1 < ε → U = 1 := by
  obtain ⟨ε,pos,ok⟩ := separated G
  exact ⟨ε,pos,fun U hu hc => ok _ hu (lift hu hc)⟩

end Center
end CutOverlaps.Dictionary.MetricCode
end
