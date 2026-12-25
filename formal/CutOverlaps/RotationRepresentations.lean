import CutOverlaps.RotationCenter

/-! A fixed additive error in a Lipschitz estimate can be removed by
taking powers. All constants are independent of the target dimension. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

theorem step_le_two (U : Turn K) : Rotor.step U ≤ 2 := by
  refine gap_le (by norm_num) fun x => ?_
  simpa only [U.norm_map,two_mul] using norm_sub_le (U x) x

theorem step_pow (U : Turn K) (n : ℕ) :
    Rotor.step (U^n) ≤ n * Rotor.step U := by
  induction n with
  | zero => simp only [pow_zero,step_eq.mpr rfl,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (step_product _ _).trans (add_le_add ih le_rfl)

theorem power_bound {j : ℕ} (pj : 0 < (j:ℝ))
    (low : ∀ n : ℕ, n < j → Rotor.step (U^n) ≤ 1/2) :
    Rotor.step U ≤ 4 / (j:ℝ) := by
  refine gap_le (by positivity) fun x => ?_
  let y := U x - x
  have approx (n : ℕ) (hn : n ≤ j) :
      ‖(U^n) x - (x + (n:ℝ) • y)‖ ≤ (n:ℝ)*(‖y‖/2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have le := (step_eval (U^n) y).trans
        (mul_le_mul_of_nonneg_right (low n hn) (norm_nonneg y))
      rw [Rotor.increment,Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
      have form : (U^n) x + (U^n) (U x - x) - (x + ((n:ℝ) • y + y)) =
          ((U^n) x - (x + (n:ℝ) • y)) + ((U^n) y - y) := by unfold y;abel
      rw [form]
      exact (norm_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hn)) (by linarith only [le]))
  have bound := norm_sub_le ((U^j) x) x
  rw [(U^j).norm_map] at bound
  have pay := norm_sub_le ((U^j) x - x) ((U^j) x - (x+(j:ℝ) • y))
  rw [show (U^j) x - x - ((U^j) x - (x+(j:ℝ) • y)) = (j:ℝ) • y by abel,
    norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at pay
  change ‖y‖ ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ pj]
  linarith only [pay,approx j le_rfl,bound]

theorem remove_error (ρ : H →* Turn J) {L : ℝ} (pos : 0 < L)
    (rough : ∀ x : H, Rotor.step (ρ x) ≤ 1/4 + L * Rotor.step x.val)
    (x : H) : Rotor.step (ρ x) ≤ 16 * L * Rotor.step x.val := by
  by_cases eq : x.val = 1
  · have hx : x = 1 := Subtype.ext eq
    rw [hx,map_one,step_eq.mpr rfl]
    have := step_nn (1 : H).val
    positivity
  have px : 0 < Rotor.step x.val := (step_nn _).lt_of_ne (Ne.symm (mt step_eq.mp eq))
  let d := L * Rotor.step x.val
  have pd : 0 < d := mul_pos pos px
  let j := ⌈(1/4 : ℝ) / d⌉₊
  have lo : (1/4 : ℝ) / d ≤ j := Nat.le_ceil _
  have pj : 0 < (j:ℝ) := lt_of_lt_of_le (by positivity) lo
  have low (n : ℕ) (hn : n < j) : Rotor.step ((ρ x)^n) ≤ 1/2 := by
    have ht : (n:ℝ) < (1/4 : ℝ) / d := Nat.lt_ceil.mp hn
    rw [←map_pow]
    apply (rough _).trans
    rw [Subgroup.coe_pow]
    have le := mul_le_mul_of_nonneg_left (step_pow x.val n) pos.le
    have hit := (lt_div_iff₀ pd).mp ht
    unfold d at hit
    linarith only [le,hit]
  apply (power_bound pj low).trans
  rw [div_le_iff₀ pj]
  have t := (div_le_iff₀ pd).mp lo
  unfold d at t
  linarith only [t]


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! A strictly convex conjugation-invariant size on real operators.
Its first summand controls the existing operator metric directly. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

def energy (X : Endo K) := ∑ i, ‖X (EuclideanSpace.basisFun K ℝ i)‖ ^ 2

theorem energy_nn (X : Endo K) : 0 ≤ energy X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_zero (eq : energy X = 0) : X = 0 := by
  have all := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp eq
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun K ℝ).toBasis.ext
  intro i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (all i (Finset.mem_univ _)))

theorem energy_basis (X : Endo K) (v : OrthonormalBasis K ℝ (Space K)) :
    ∑ i, ‖X (v i)‖ ^ 2 = energy (ContinuousLinearMap.adjoint X) := by
  let e := EuclideanSpace.basisFun K ℝ
  calc
    _ = ∑ i, ∑ j, ‖⟪X (v i),e j⟫‖^2 :=
      Finset.sum_congr rfl fun i _ => (e.sum_sq_norm_inner_left _).symm
    _ = ∑ j, ∑ i, ‖⟪v i,ContinuousLinearMap.adjoint X (e j)⟫‖^2 := by
      rw [Finset.sum_comm]
      simp only [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := Finset.sum_congr rfl fun j _ => v.sum_sq_norm_inner_right _

def rotate (W : Turn K) (X : Endo K) :=
  Rotor.matrix W * X * Rotor.matrix W⁻¹

theorem energy_rotate (W : Turn K) (X : Endo K) :
    energy (rotate W X) = energy X := by
  let e := EuclideanSpace.basisFun K ℝ
  apply Eq.trans _ ((energy_basis X e).symm)
  rw [←energy_basis X (e.map W⁻¹)]
  apply Finset.sum_congr rfl
  intro i _
  change ‖W (X (W⁻¹ (e i)))‖ ^ 2 = ‖X (W⁻¹ (e i))‖ ^ 2
  rw [W.norm_map]

theorem rotate_le (W : Turn K) (X : Endo K) : ‖rotate W X‖ ≤ ‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖W (X (W⁻¹ x))‖ ≤ _
  rw [W.norm_map]
  simpa only [W⁻¹.norm_map] using X.le_opNorm (W⁻¹ x)

theorem energy_parallelogram (X Y : Endo K) :
    energy (X+Y) + energy (X-Y) = 2 * (energy X+energy Y) := by
  unfold energy
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => parallelogram_law_with_norm ℝ _ _


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Comparison with operator distance and the equality case for an
average with a conjugate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

def cost (X : Endo K) := ‖X‖ + √(energy X)

theorem cost_lo (X : Endo K) : ‖X‖ ≤ cost X :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem cost_hi (X : Endo K) :
    cost X ≤ (1 + √(Fintype.card K : ℝ)) * ‖X‖ := by
  have le : energy X ≤ (Fintype.card K : ℝ) * ‖X‖^2 := by
    calc
      energy X ≤ ∑ _ : K, ‖X‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        simpa only [(EuclideanSpace.basisFun K ℝ).orthonormal.norm_eq_one i,mul_one]
          using X.le_opNorm (EuclideanSpace.basisFun K ℝ i)
      _ = _ := by simp
  have h := Real.sqrt_le_sqrt le
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  rw [add_mul,one_mul]
  exact add_le_add le_rfl h

theorem cost_scale (nn : 0 ≤ t) (X : Endo K) :
    cost (t • X) = t * cost X := by
  have sq : energy (t • X) = t^2 * energy X := by
    unfold energy
    rw [Finset.mul_sum]
    simp only [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg nn,mul_pow]
  rw [cost,sq,norm_smul,Real.norm_of_nonneg nn,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq nn,
    cost,mul_add]

theorem continuous_cost : Continuous (cost (K := K)) := by
  unfold cost energy
  fun_prop

theorem cost_rigid (W : Turn K) (X : Endo K)
    (ge : cost X ≤ cost ((2:ℝ)⁻¹ • (X + rotate W X))) :
    rotate W X = X := by
  have le := (norm_add_le X (rotate W X)).trans (add_le_add le_rfl (rotate_le W X))
  rw [cost_scale (by norm_num)] at ge
  unfold cost at ge
  have bound : 2 * √(energy X) ≤ √(energy (X + rotate W X)) := by
    linarith only [le,ge]
  have high := pow_le_pow_left₀ (by positivity) bound 2
  rw [mul_pow,Real.sq_sqrt (energy_nn _),Real.sq_sqrt (energy_nn _)] at high
  have sum := energy_parallelogram X (rotate W X)
  rw [energy_rotate] at sum
  exact (sub_eq_zero.mp (energy_zero ((energy_nn _).antisymm'
    (by linarith only [high,sum])))).symm

def toll (U : Turn K) := cost (Rotor.matrix U - Rotor.matrix 1)

theorem toll_lo (U : Turn K) : Rotor.step U ≤ toll U := by
  rw [Rotor.step,Rotor.gap,dist_eq_norm]
  exact cost_lo _

theorem toll_hi (U : Turn K) :
    toll U ≤ (1 + √(Fintype.card K : ℝ)) * Rotor.step U := by
  rw [Rotor.step,Rotor.gap,dist_eq_norm]
  exact cost_hi _

theorem continuous_toll : Continuous (toll (K := K)) :=
  continuous_cost.comp ((matrix_isometry (K := K)).continuous.sub continuous_const)


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! For a continuous orthogonal representation, a maximal quotient
above the fixed threshold 1/4 is achieved away from the identity. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

structure Peak (H : Subgroup (Turn K)) (J : Type*) [Fintype J] where
  rep : H →* Turn J
  cont : Continuous rep
  L : ℝ
  pos : 0 < L
  x : H
  high : ∀ u : H, Rotor.step (rep u) ≤ 1/4 + L * toll u.val
  eq : Rotor.step (rep x) = 1/4 + L * toll x.val

theorem toll_nn (W : Turn K) : 0 ≤ toll W :=
  (step_nn _).trans (toll_lo _)

theorem continuous_step : Continuous (Rotor.step (K := K)) :=
  continuous_id.dist continuous_const

theorem peak [CompactSpace H] (ρ : H →* Turn J) (co : Continuous ρ)
    (u : H) (nn : 0 ≤ t) (bad : 1/4 + t * toll u.val < Rotor.step (ρ u)) :
    ∃ e : Peak H J, t < e.L := by
  let S := {v : H | 1/4 ≤ Rotor.step (ρ v)}
  have cl : IsClosed S := isClosed_le continuous_const (continuous_step.comp co)
  have hu : u ∈ S := (le_add_of_nonneg_right (mul_nonneg nn (toll_nn _))).trans bad.le
  have nz (v : H) (hv : v ∈ S) : 0 < toll v.val := by
    refine lt_of_le_of_ne (toll_nn _ ) ?_
    intro eq
    have he : v = 1 := Subtype.ext (step_eq.mp
      ((toll_lo _).trans_eq eq.symm |>.antisymm (step_nn _)))
    change 1/4 ≤ Rotor.step (ρ v) at hv
    rw [he,map_one,step_eq.mpr rfl] at hv
    norm_num at hv
  let R (v : H) := (Rotor.step (ρ v) - 1/4) / toll v.val
  have con : ContinuousOn R S :=
    ((continuous_step.comp co).sub continuous_const).continuousOn.div
      (continuous_toll.comp continuous_subtype_val).continuousOn fun v hv => (nz v hv).ne'
  obtain ⟨x,hx,top⟩ := cl.isCompact.exists_isMaxOn ⟨u,hu⟩ con
  have gt : t < R x := by
    apply lt_of_lt_of_le _ (top hu)
    unfold R
    rw [lt_div_iff₀ (nz u hu)]
    linarith only [bad]
  have pos := nn.trans_lt gt
  have eq : Rotor.step (ρ x) = 1/4 + R x * toll x.val := by
    unfold R
    rw [div_mul_cancel₀ _ (nz x hx).ne']
    ring
  have high (v : H) : Rotor.step (ρ v) ≤ 1/4 + R x * toll v.val := by
    by_cases hv : v ∈ S
    · have h := (div_le_iff₀ (nz v hv)).mp (top hv)
      linarith only [h]
    exact (not_le.mp (show ¬1/4 ≤ Rotor.step (ρ v) from hv)).le.trans
      (le_add_of_nonneg_right (mul_nonneg pos.le (toll_nn _)))
  exact ⟨⟨ρ,co,R x,pos,x,high,eq⟩,gt⟩

def factor (K : Type*) [Fintype K] : ℝ := 16 * (1 + √(Fintype.card K : ℝ))

theorem factor_pos (K : Type*) [Fintype K] : 0 < factor K := by unfold factor;positivity

theorem lip (ρ : H →* Turn J) {L : ℝ} (pos : 0 < L)
    (rough : ∀ u : H, Rotor.step (ρ u) ≤ 1/4 + L * toll u.val)
    (u : H) : Rotor.step (ρ u) ≤ factor K * L * Rotor.step u.val := by
  let C := 1 + √(Fintype.card K : ℝ)
  have cl : 0 < L * C := by unfold C; positivity
  rw [show factor K * L = 16 * (L*C) by unfold factor C; ring]
  apply remove_error ρ cl _ u
  intro v
  rw [mul_assoc]
  exact (rough v).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (toll_hi _) pos.le))


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! First differences of products, inverses, and conjugates of rotations
at a common vanishing scale. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

def slope (t : ℝ) (U : Turn K) := t⁻¹ • (Rotor.matrix U - (1 : Endo K))

theorem scale_left (t : ℝ) (X Y : Endo K) :
    (t • X) * Y = t • (X*Y) := rfl

theorem scale_right (t : ℝ) (X Y : Endo K) :
    X * (t • Y) = t • (X*Y) :=
  DFunLike.ext _ _ fun x => map_smul X t (Y x)

theorem slope_mul (t : ℝ) (U W : Turn K) :
    slope t (U*W) = slope t U * Rotor.matrix W + slope t W := by
  unfold slope
  have split : Rotor.matrix (U*W) - (1 : Endo K) =
      (Rotor.matrix U - 1) * Rotor.matrix W + (Rotor.matrix W - 1) := by
    rw [sub_mul,one_mul,sub_add_sub_cancel]
    rfl
  rw [split,smul_add,scale_left]

theorem slope_inv (t : ℝ) (U : Turn K) :
    slope t U⁻¹ = -(slope t U * Rotor.matrix U⁻¹) := by
  have e := slope_mul t U U⁻¹
  rw [mul_inv_cancel,show slope t (1:Turn K) = 0 by
      change t⁻¹ • ((1:Endo K)-1) = 0
      rw [sub_self,smul_zero]] at e
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e.symm)

theorem slope_conj (t : ℝ) (W U : Turn K) :
    slope t (W*U*W⁻¹) = rotate W (slope t U) := by
  unfold slope rotate
  rw [scale_right,scale_left,mul_sub,sub_mul,mul_one]
  have e : Rotor.matrix W * Rotor.matrix W⁻¹ = 1 :=
    congrArg Rotor.matrix (mul_inv_cancel W)
  rw [e]
  rfl

variable {r : ℕ → ℝ} {u v : ℕ → Turn K}

structure Approach (r : ℕ → ℝ) (u : ℕ → Turn K) (X : Endo K) : Prop where
  base : Tendsto u atTop (𝓝 1)
  dir : Tendsto (fun i => slope (r i) (u i)) atTop (𝓝 X)

theorem Approach.mat (h : Approach r u X) :
    Tendsto (fun i => Rotor.matrix (u i)) atTop (𝓝 (1:Endo K)) :=
  ((matrix_isometry (K := K)).continuous.tendsto _).comp h.base

theorem Approach.mul (h : Approach r u X) (k : Approach r v Y) :
    Approach r (fun i => u i * v i) (X+Y) := by
  have small := h.base.mul k.base
  have dir := (h.dir.mul k.mat).add k.dir
  rw [one_mul] at small
  rw [mul_one] at dir
  exact ⟨small,dir.congr fun i => (slope_mul _ _ _).symm⟩

theorem Approach.inverse (h : Approach r u X) :
    Approach r (fun i => (u i)⁻¹) (-X) := by
  have small := h.base.inv
  rw [inv_one] at small
  have mat : Tendsto (fun i => Rotor.matrix (u i)⁻¹) atTop (𝓝 (1:Endo K)) :=
    ((matrix_isometry (K := K)).continuous.tendsto _).comp small
  have dir := (h.dir.mul mat).neg
  rw [mul_one] at dir
  exact ⟨small,dir.congr fun i => (slope_inv _ _).symm⟩

theorem Approach.conjugate (h : Approach r u X) (W : Turn K) :
    Approach r (fun i => W * u i * W⁻¹) (rotate W X) := by
  have small := ((tendsto_const_nhds (x := W)).mul h.base).mul
    (tendsto_const_nhds (x := W⁻¹))
  rw [mul_one,mul_inv_cancel] at small
  have dir := ((tendsto_const_nhds (x := Rotor.matrix W)).mul h.dir).mul
    (tendsto_const_nhds (x := Rotor.matrix W⁻¹))
  exact ⟨small,dir.congr fun i => (slope_conj _ _ _).symm⟩

theorem Approach.perturb (h : Approach r u X) (k : Approach r v ((2:ℝ)⁻¹ • X))
    (W : Turn K) :
    Approach r (fun i => u i * ((W * v i * W⁻¹) * (v i)⁻¹))
      ((2:ℝ)⁻¹ • (X + rotate W X)) := by
  have p := h.mul ((k.conjugate W).mul k.inverse)
  have eq : X + (rotate W ((2:ℝ)⁻¹ • X) + -((2:ℝ)⁻¹ • X)) =
      (2:ℝ)⁻¹ • (X + rotate W X) := by
    unfold rotate
    rw [scale_right,scale_left]
    module
  rwa [eq] at p


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! If all conjugates of a limit rotation commute with that rotation,
connectedness of the approximating groups rules out a nontrivial orbit.
The groups can vary along the sequence. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

def centralizer (U : Turn K) := {W : Turn K | U*W = W*U}

theorem centralizer_ne (U : Turn K) : (centralizer U).Nonempty :=
  ⟨1,by simp [centralizer]⟩

theorem centralizer_gap (h : Commute U (W*U*W⁻¹))
    (near : Metric.infDist W (centralizer U) < 1/4) : W ∈ centralizer U := by
  obtain ⟨A,hA,small⟩ := (Metric.infDist_lt_iff (centralizer_ne U)).mp near
  have ha : Commute U A := hA
  have eq : W*A⁻¹*U*(W*A⁻¹)⁻¹ = W*U*W⁻¹ := by
    rw [mul_assoc W A⁻¹ U,←ha.inv_right.eq]
    group
  have tiny : dist (W*A⁻¹) 1 < 1/4 := by
    rw [CompactTurn.dist_one,step_quotient]
    exact small
  have hc := Center.central_small (U := U) (by rwa [eq]) tiny
  change U*W = W*U
  simpa only [inv_mul_cancel_right] using (hc.mul_right ha).eq

theorem commute_of_limits [PreconnectedSpace H]
    {ρ : ℕ → H →* Turn J} (co : ∀ n, Continuous (ρ n)) {v : ℕ → Turn J}
    {V B : Turn J} {h : H} (vl : Tendsto v atTop (𝓝 V))
    (bl : Tendsto (fun n => ρ n h) atTop (𝓝 B))
    (small : ∀ u : ℕ → H, Tendsto (fun n =>
      dist (v n * (ρ n (u n) * v n * (ρ n (u n))⁻¹))
        ((ρ n (u n) * v n * (ρ n (u n))⁻¹) * v n)) atTop (𝓝 0)) :
    Commute V B := by
  by_contra bad
  have cl : IsClosed (centralizer V) :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  let F := fun A => Metric.infDist A (centralizer V)
  have c : Continuous F := Metric.continuous_infDist_pt _
  have pos : 0 < F B := (cl.notMem_iff_infDist_pos (centralizer_ne V)).mp bad
  have mid (n : ℕ) : ∃ a : H, F (ρ n a) = min (1/8) (F (ρ n h)) := by
    apply intermediate_value_univ 1 h (c.comp (co n))
    change min (1/8) (F (ρ n h)) ∈ Icc (F (ρ n 1)) (F (ρ n h))
    have zero : F (ρ n 1) = 0 := Metric.infDist_zero_of_mem
      (by simp [centralizer])
    rw [zero]
    exact ⟨le_min (by norm_num) Metric.infDist_nonneg,min_le_right _ _⟩
  choose u hu using mid
  obtain ⟨A,a,inc,al⟩ := CompactSpace.tendsto_subseq (fun n => ρ n (u n))
  have same : F A = min (1/8) (F B) := by
    refine tendsto_nhds_unique ((c.tendsto _).comp al) ?_
    have fg := (c.tendsto _).comp bl
    exact (((tendsto_const_nhds (x := (1/8:ℝ))).min fg).comp inc.tendsto_atTop).congr
      (fun i => (hu (a i)).symm)
  have vl' := vl.comp inc.tendsto_atTop
  have conj := (al.mul vl').mul al.inv
  have cmp : Commute V (A*V*A⁻¹) := dist_eq_zero.mp
    (tendsto_nhds_unique ((vl'.mul conj).dist (conj.mul vl'))
      ((small u).comp inc.tendsto_atTop))
  have near : F A < 1/4 := same.trans_lt
    ((min_le_left _ _).trans_lt (by norm_num))
  have zero : F A = 0 := Metric.infDist_zero_of_mem (centralizer_gap cmp near)
  exact (lt_min (by norm_num) pos).ne (zero.symm.trans same)


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! At a maximal quotient both the rescaled radius and the speed are
controlled. A perturbation by a commutator of small rotations therefore
has vanishing effect on the target. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

theorem switch (U W : Turn K) :
    dist (U * W) (W * U) ≤ 2 * Rotor.step U * Rotor.step W := by
  let A := Rotor.matrix U - (1 : Endo K)
  let B := Rotor.matrix W - (1 : Endo K)
  have e : Rotor.matrix (U*W) - Rotor.matrix (W*U) = A*B - B*A := by
    change Rotor.matrix U * Rotor.matrix W - Rotor.matrix W * Rotor.matrix U = _
    unfold A B
    simp only [sub_mul,mul_sub,mul_one,one_mul]
    abel
  change Rotor.gap (U*W) (W*U) ≤ _
  rw [Rotor.gap,dist_eq_norm,e]
  have h := (norm_sub_le (A*B) (B*A)).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  rw [Rotor.step,Rotor.step,Rotor.gap,Rotor.gap,dist_eq_norm,dist_eq_norm]
  change ‖A*B - B*A‖ ≤ 2 * ‖A‖ * ‖B‖
  exact h.trans_eq (by ring)

namespace Peak

variable (e : Peak H J)

def radius := Rotor.step e.x.val

theorem active : 1/4 ≤ Rotor.step (e.rep e.x) :=
  e.eq.symm ▸ le_add_of_nonneg_right (mul_nonneg e.pos.le (toll_nn _))

theorem positive : 0 < e.radius := by
  apply (step_nn _).lt_of_ne
  intro hz
  have hx : e.x = 1 := Subtype.ext (step_eq.mp hz.symm)
  have bad := e.active
  rw [hx,map_one,step_eq.mpr rfl] at bad
  norm_num at bad

theorem lower : 1/4 ≤ factor K * e.L * e.radius :=
  e.active.trans (lip e.rep e.pos e.high _)

theorem upper : e.L * e.radius ≤ 2 := by
  apply (mul_le_mul_of_nonneg_left (toll_lo e.x.val) e.pos.le).trans
  linarith only [e.eq,step_le_two (e.rep e.x)]

theorem bound (u v : H) :
    dist (e.rep u) (e.rep v) ≤ factor K * e.L * dist u.val v.val := by
  have h := lip e.rep e.pos e.high (u*v⁻¹)
  rw [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,step_quotient,step_quotient] at h
  exact h

theorem switch_bound (y h : H) (near : Rotor.step y.val ≤ e.radius) :
    dist (e.rep y * (e.rep h * e.rep y * (e.rep h)⁻¹))
      ((e.rep h * e.rep y * (e.rep h)⁻¹) * e.rep y)
    ≤ 4 * factor K * e.radius := by
  let z := h*y*h⁻¹
  have eq : Rotor.step z.val = Rotor.step y.val := step_conjugate _ _
  have top := e.bound (y*z) (z*y)
  unfold z at top
  rw [map_mul,map_mul,map_mul,map_inv,map_mul,map_mul,map_mul,map_inv] at top
  apply top.trans
  have le := switch y.val z.val
  rw [eq] at le
  have h' := le.trans (mul_le_mul (mul_le_mul_of_nonneg_left near (by norm_num))
    near (step_nn _) (mul_nonneg (by norm_num) e.positive.le))
  apply (mul_le_mul_of_nonneg_left h' (mul_nonneg (factor_pos _).le e.pos.le)).trans
  calc
    factor K * e.L * (2*e.radius*e.radius) =
        2 * factor K * e.radius * (e.L * e.radius) := by ring
    _ ≤ 2 * factor K * e.radius * 2 := mul_le_mul_of_nonneg_left e.upper
      (mul_nonneg (mul_nonneg (by norm_num) (factor_pos _).le) e.positive.le)
    _ = _ := by ring

end Peak

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Approximate half steps along a limiting direction of rotations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

theorem near_half (pt : 0 < t) (unit : ‖X‖ = 1)
    (h : ∀ x : Space K, ‖U x-x‖ ≤ (t/2)*‖X x‖ ∧
      ‖U x - (x + (t/2) • X x)‖ ≤ (t/2)^2*‖x‖) :
    Rotor.step U ≤ t ∧ dist (slope t U) ((2:ℝ)⁻¹ • X) ≤ t/4 := by
  constructor
  · refine gap_le pt.le fun x => ?_
    have hi := X.le_opNorm x
    rw [unit,one_mul] at hi
    exact (h x).1.trans (mul_le_mul (by linarith only [pt]) hi
       (norm_nonneg _) pt.le)
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have eq : (slope t U - (2:ℝ)⁻¹ • X) x = t⁻¹ • (U x - (x + (t/2) • X x)) := by
    have a : t⁻¹ * (t/2) = (2:ℝ)⁻¹ := by field_simp
    change t⁻¹ • (U x - x) - (2:ℝ)⁻¹ • (X x) = _
    rw [←sub_sub,smul_sub t⁻¹ (U x - x),smul_smul,a]
  rw [eq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pt).le]
  exact (mul_le_mul_of_nonneg_left (h x).2 (inv_pos.mpr pt).le).trans_eq
    (by field_simp; ring)

variable {r : ℕ → ℝ} {u : ℕ → Turn K}

theorem half (good : follow (CompactTurn.component H) X) (unit : ‖X‖ = 1)
    (pos : ∀ n, 0 < r n) (small : Tendsto r atTop (𝓝 0)) :
    ∃ y : ℕ → H, (∀ n, Rotor.step (y n).val ≤ r n) ∧
      Approach r (fun n => (y n).val) ((2:ℝ)⁻¹ • X) := by
  choose v mem approx using fun n => good (r n / 2) (half_pos (pos n)).le
  have h (n) := near_half (pos n) unit (approx n)
  refine ⟨fun n => ⟨v n,CompactTurn.within _ (mem n)⟩,fun n => (h n).1,?_,?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (h i).1) small
  rw [tendsto_iff_dist_tendsto_zero]
  have s := small.div_const 4
  rw [zero_div] at s
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (h i).2) s


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Unscaled errors in the target cost only a bounded amount after
normalization by the input radius, even when that radius tends to zero. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

namespace Peak

variable (e : Peak H J)

theorem compare (u : H) :
    e.radius⁻¹ * toll e.x.val ≤ e.radius⁻¹ * toll u.val +
      4 * factor K * dist (e.rep e.x) (e.rep u) := by
  have gap := dist_triangle (e.rep e.x) (e.rep u) 1
  rw [CompactTurn.dist_one,CompactTurn.dist_one] at gap
  have le : e.L * (toll e.x.val - toll u.val) ≤ dist (e.rep e.x) (e.rep u) := by
    linarith only [gap,e.high u,e.eq]
  have fact : 1 ≤ e.L * (e.radius * (4 * factor K)) := by linarith only [e.lower]
  have pay := (mul_le_mul_of_nonneg_right fact
    (dist_nonneg (x := e.rep e.x) (y := e.rep u)))
  rw [one_mul] at pay
  have high := (mul_le_mul_iff_right₀ e.pos).mp
    ((le.trans pay).trans_eq (mul_assoc e.L _ _))
  rw [←sub_le_iff_le_add',←mul_sub,inv_mul_le_iff₀ e.positive]
  exact high.trans_eq (by ring)

theorem radius_limit {e : ℕ → Peak H J}
    (high : ∀ n : ℕ, n+1 < (e n).L) :
    Tendsto (fun n => (e n).radius) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
  rw [mul_zero] at h
  refine squeeze_zero (fun i => (e i).positive.le) ?_ h
  intro n
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ) < n+1),mul_comm]
  exact (mul_le_mul_of_nonneg_right (high n).le (e n).positive.le).trans (e n).upper

end Peak

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! If a limiting tangent commutes with every group element, then its
small nonzero motions arise as central limits of actual powers. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

theorem pow_dist (U W : Turn K) (j : ℕ) :
    dist (U^j) (W^j) ≤ j * dist U W := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (mul_dist _ _ _ _).trans (add_le_add ih le_rfl)

theorem scale_dist (pos : 0 < t) (U W : Turn K) :
    dist U W = t * dist (slope t U) (slope t W) := by
  change Rotor.gap U W = _
  have split : slope t U - slope t W = t⁻¹ • (Rotor.matrix U - Rotor.matrix W) := by
    have e := smul_sub t⁻¹ (Rotor.matrix U - (1 : Endo K)) (Rotor.matrix W - 1)
    rw [sub_sub_sub_cancel_right] at e
    exact e.symm
  rw [Rotor.gap,dist_eq_norm,dist_eq_norm,split,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,mul_inv_cancel_left₀ pos.ne']

theorem conjugate_bound (j : ℕ) (U W : Turn K) (pos : 0 < Rotor.step U) :
    dist (W*U^j*W⁻¹) (U^j) ≤ (j * Rotor.step U) *
      dist (rotate W (Rotor.direction U)) (Rotor.direction U) := by
  rw [show W * U ^ j * W⁻¹ = (W * U * W⁻¹)^j from map_pow (MulAut.conj W) U j]
  refine (pow_dist _ _ _).trans_eq ?_
  rw [scale_dist pos,slope_conj,mul_assoc]
  rfl

variable {u : ℕ → H}

theorem central_power (pos : ∀ i, 0 < Rotor.step (u i).val)
    (lim : Tendsto (fun i => Rotor.direction (u i).val) atTop (𝓝 X))
    (fixed : ∀ W ∈ H, rotate W X = X)
    {j : ℕ → ℕ} {V : Turn K}
    (dt : Tendsto (fun i => (j i:ℝ)*Rotor.step (u i).val) atTop (𝓝 t))
    (conv : Tendsto (fun i => (u i).val ^ j i) atTop (𝓝 V)) :
    Center.central H V := by
  intro W hw
  have rc : Continuous (rotate W) := by unfold rotate; fun_prop
  have near := dt.mul (((rc.tendsto _).comp lim).dist lim)
  rw [fixed W hw,dist_self,mul_zero] at near
  have clipped := squeeze_zero (fun _ => dist_nonneg)
    (fun i => conjugate_bound (j i) _ W (pos i)) near
  have wl := ((tendsto_const_nhds (x := W)).mul conv).mul
    (tendsto_const_nhds (x := W⁻¹))
  have eq : W*V*W⁻¹ = V := dist_eq_zero.mp (tendsto_nhds_unique (wl.dist conv) clipped)
  exact (mul_inv_eq_iff_eq_mul.mp eq).symm

theorem nonzero_power (pos : ∀ i, 0 < Rotor.step (u i).val)
    (lim : Tendsto (fun i => Rotor.direction (u i).val) atTop (𝓝 X))
    (unit : ‖X‖ = 1) (pt : 0 < t) (lt : t < 1) {j : ℕ → ℕ}
    (dt : Tendsto (fun i => (j i:ℝ)*Rotor.step (u i).val) atTop (𝓝 t))
    (conv : Tendsto (fun i => (u i).val ^ j i) atTop (𝓝 1)) : False := by
  have high : ‖t • X‖ ≤ t^2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun z => ?_
    have here := evaluate (((matrix_isometry (K := K)).continuous.tendsto _).comp conv) z
    have dy := evaluate lim z
    have const : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
    have bound := le_of_tendsto_of_tendsto' (here.sub (const.add (dt.smul dy))).norm
      ((dt.pow 2).mul_const ‖z‖) (fun n => Rotor.remainder (pos n) z (j n))
    change ‖z - (z + t • (X z))‖ ≤ _ at bound
    rwa [←sub_sub,sub_self,zero_sub,norm_neg] at bound
  rw [norm_smul,Real.norm_of_nonneg pt.le,unit,mul_one,sq] at high
  exact not_lt_of_ge high (mul_lt_of_lt_one_right pt lt)


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! On the scale of a peak, some subsequence of conjugating corrections
has asymptotically trivial target, for any fixed conjugating element. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

def correction (h y : H) := h*y*h⁻¹*y⁻¹

theorem vanishing [PreconnectedSpace H] {e : ℕ → Peak H J} {y : ℕ → H}
    (small : Tendsto (fun i => (e i).radius) atTop (𝓝 0))
    (near : ∀ i, Rotor.step (y i).val ≤ (e i).radius)
    (h : H) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Tendsto (fun i =>
      dist ((e (a i)).rep (e (a i)).x)
        ((e (a i)).rep ((e (a i)).x * correction h (y (a i))))) atTop (𝓝 0) := by
  let p (n : ℕ) := ((e n).rep (y n), (e n).rep h)
  obtain ⟨⟨V,B⟩,a,inc,lim⟩ := CompactSpace.tendsto_subseq p
  have vl : Tendsto (fun i => (e (a i)).rep (y (a i))) atTop (𝓝 V) := (continuous_fst.tendsto _).comp lim
  have bl : Tendsto (fun i => (e (a i)).rep h) atTop (𝓝 B) := (continuous_snd.tendsto _).comp lim
  have eq : Commute V B := by
    refine commute_of_limits (ρ := fun i => (e (a i)).rep)
      (fun _ => Peak.cont _) vl bl ?_
    intro u
    have tend := (small.comp inc.tendsto_atTop).const_mul (4 * factor K)
    rw [mul_zero] at tend
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun i => (e (a i)).switch_bound _ (u i) (near _)) tend
  have one : B*V*B⁻¹*V⁻¹ = 1 := by rw [←eq.eq]; group
  have target := ((bl.mul vl).mul bl.inv).mul vl.inv
  rw [one] at target
  have zero := (continuous_step.tendsto _).comp target
  rw [step_eq.mpr rfl] at zero
  refine ⟨a,inc,zero.congr fun i => ?_⟩
  simp only [Function.comp_apply,correction,map_mul,map_inv]
  rw [dist_comm]
  exact (by simpa only [mul_one] using (Rotor.left ((e (a i)).rep (e (a i)).x)
    ((e (a i)).rep h * (e (a i)).rep (y (a i)) * ((e (a i)).rep h)⁻¹ *
      ((e (a i)).rep (y (a i)))⁻¹) 1).symm)


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! A maximal rescaled input is no more expensive than its average
with any conjugate. Strict convexity makes its limiting direction central. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

theorem normalized (pos : 0 < t) (U : Turn K) :
    cost (slope t U) = t⁻¹ * toll U := cost_scale (inv_pos.mpr pos).le _

variable {e : ℕ → Peak H J}

theorem compare_limit {v : ℕ → H}
    (h : Approach (fun i => (e i).radius) (fun i => (e i).x.val) X)
    (k : Approach (fun i => (e i).radius) (fun i => (v i).val) Y)
    {a : ℕ → ℕ} (inc : StrictMono a)
    (lim : Tendsto (fun i => dist ((e (a i)).rep (e (a i)).x)
      ((e (a i)).rep (v (a i)))) atTop (𝓝 0)) : cost X ≤ cost Y := by
  have l := ((continuous_cost.tendsto _).comp h.dir).comp inc.tendsto_atTop
  have r := ((continuous_cost.tendsto _).comp k.dir).comp inc.tendsto_atTop
  have r' := r.add (lim.const_mul (4 * factor K))
  rw [mul_zero,add_zero] at r'
  refine le_of_tendsto_of_tendsto' l r' fun i => ?_
  simp only [Function.comp_apply,normalized (e (a i)).positive]
  exact (e (a i)).compare _

theorem rigidity [CompactSpace H] [PreconnectedSpace H]
    (small : Tendsto (fun i => (e i).radius) atTop (𝓝 0))
    (lim : Tendsto (fun i => Rotor.direction (e i).x.val) atTop (𝓝 X))
    (unit : ‖X‖ = 1) (W : Turn K) (mem : W ∈ H) :
    rotate W X = X := by
  have pos (i) := (e i).positive
  have original : Approach (fun i => (e i).radius) (fun i => (e i).x.val) X :=
    ⟨tendsto_iff_dist_tendsto_zero.mpr small,lim⟩
  have good := CompactTurn.reach (u := fun i => (e i).x) pos small lim
  obtain ⟨y,near,k⟩ := half good unit pos small
  let h : H := ⟨W,mem⟩
  obtain ⟨a,inc,z⟩ := vanishing small near h
  exact cost_rigid _ _ (compare_limit (v := fun i => (e i).x * correction h (y i))
    original (original.perturb k W) inc z)


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Diverging extremal speeds force nonidentity central elements
arbitrarily close to the identity. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

variable [CompactSpace H] [PreconnectedSpace H]

theorem obstruction {e : ℕ → Peak H J}
    (small : Tendsto (fun i => (e i).radius) atTop (𝓝 0))
    (lim : Tendsto (fun i => Rotor.direction (e i).x.val) atTop (𝓝 X))
    (pt : 0 < t) (lt : t < 1) :
    ∃ V ∈ H, Center.central H V ∧ dist V 1 ≤ t ∧ V ≠ 1 := by
  let u (i : ℕ) := (e i).x
  have pos (i) := (e i).positive
  have unit : ‖X‖ = 1 := tendsto_nhds_unique lim.norm
    (tendsto_const_nhds.congr fun i => (direction_norm (pos i)).symm)
  have fixed := rigidity small lim unit
  let j (i : ℕ) := Rotor.count t (u i).val
  obtain ⟨V,a,inc,conv⟩ := CompactSpace.tendsto_subseq (fun i => u i ^ j i)
  have vl : Tendsto (fun i => (u (a i)).val ^ j (a i)) atTop (𝓝 V.val) :=
    (continuous_subtype_val.tendsto _).comp conv
  have dt := (CompactTurn.times (u := u) pos small pt.le).comp inc.tendsto_atTop
  have dl := lim.comp inc.tendsto_atTop
  have central := central_power (u := u ∘ a) (j := j ∘ a) (fun i => pos (a i)) dl fixed dt vl
  refine ⟨V.val,V.property,central,?_,?_⟩
  · exact le_of_tendsto_of_tendsto' ((continuous_step.tendsto _).comp vl) dt
      (fun i => step_pow _ _)
  intro eq
  rw [eq] at vl
  exact nonzero_power (u := u ∘ a) (j := j ∘ a) (fun i => pos (a i)) dl unit pt lt dt vl

theorem unbounded {e : ℕ → Peak H J} (high : ∀ i, i+1 < (e i).L)
    (pt : 0 < t) (lt : t < 1) :
    ∃ V ∈ H, Center.central H V ∧ dist V 1 ≤ t ∧ V ≠ 1 := by
  have bound (i : ℕ) : Rotor.direction (e i).x.val ∈ Metric.closedBall (0 : Endo K) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,direction_norm (e i).positive]
  obtain ⟨X,_,a,inc,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  have small := (Peak.radius_limit high).comp inc.tendsto_atTop
  exact obstruction (e := e ∘ a) small lim pt lt


end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! In each fixed target dimension, all continuous orthogonal
representations of a compact connected matrix group with discrete
center have a common Lipschitz bound. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X Y : Endo K} {t b ε : ℝ}
variable {J : Type*} [Fintype J]

theorem uniform [CompactSpace H] [PreconnectedSpace H]
    (discrete : ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ H, Center.central H U → dist U 1 < ε → U = 1)
    (J : Type*) [Fintype J] :
    ∃ L : ℝ, 0 < L ∧ ∀ ρ : H →* Turn J, Continuous ρ →
    ∀ u v : H, dist (ρ u) (ρ v) ≤ L * dist u v := by
  have bounded : ∃ n : ℕ, ∀ ρ : H →* Turn J, Continuous ρ →
      ∀ u : H, Rotor.step (ρ u) ≤ 1/4 + (n+1) * toll u.val := by
    by_contra! bad
    have sel (n : ℕ) : ∃ e : Peak H J, n+1 < e.L := by
      obtain ⟨ρ,co,u,gt⟩ := bad n
      exact peak ρ co u (by positivity) gt
    choose e high using sel
    obtain ⟨δ,pd,ok⟩ := discrete
    obtain ⟨t,pt,ht⟩ := exists_between (lt_min pd zero_lt_one)
    obtain ⟨V,mem,h,le,ne⟩ := unbounded high pt (lt_min_iff.mp ht).2
    exact ne (ok _ mem h (le.trans_lt (lt_min_iff.mp ht).1))
  obtain ⟨n,bound⟩ := bounded
  have pos : 0 < (n:ℝ)+1 := by positivity
  refine ⟨factor K * (n+1),mul_pos (factor_pos _) pos,fun ρ co u v => ?_⟩
  have h := lip ρ pos (bound ρ co) (u*v⁻¹)
  rw [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,step_quotient,step_quotient] at h
  exact h

theorem derived_uniform (G : Subgroup (Turn K)) (J : Type*) [Fintype J] :
    ∃ L : ℝ, 0 < L ∧ ∀ ρ : derived G →* Turn J, Continuous ρ →
    ∀ u v : derived G, dist (ρ u) (ρ v) ≤ L * dist u v := by
  letI : CompactSpace (derived G) :=
    isCompact_iff_compactSpace.mp (derived_closed _).isCompact
  letI : PreconnectedSpace (derived G) :=
    isPreconnected_iff_preconnectedSpace.mp (derived_connected _)
  exact uniform (Center.discrete _) J

theorem bounded_rank (G : Subgroup (Turn K)) (m : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ j ≤ m, ∀ ρ : derived G →* Turn (Fin j), Continuous ρ →
    ∀ u v : derived G, dist (ρ u) (ρ v) ≤ L * dist u v := by
  induction m with
  | zero =>
    obtain ⟨L,pos,le⟩ := derived_uniform G (Fin 0)
    exact ⟨L,pos,fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact le⟩
  | succ m ih =>
    obtain ⟨L,pos,le⟩ := ih
    obtain ⟨R,_,hi⟩ := derived_uniform G (Fin (m+1))
    refine ⟨max L R,pos.trans_le (le_max_left _ _),fun j hj ρ co u v => ?_⟩
    rcases hj.eq_or_lt with he|lt
    · subst j
      exact (hi ρ co u v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    exact (le _ (Nat.le_of_lt_succ lt) ρ co u v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)


end Speed
end CutOverlaps.Dictionary.MetricCode
end
