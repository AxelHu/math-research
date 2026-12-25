import CutOverlaps.RotationAngularTests

/-! Operator norm distance on rotations, in every finite dimension. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rotor
open Orbit
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

def matrix (U : Turn K) : Endo K := U.toLinearIsometry.toContinuousLinearMap

@[simp]
theorem matrix_apply (U : Turn K) (x : Space K) : matrix U x = U x := rfl

theorem matrix_norm (U : Turn K) : ‖matrix U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [matrix_apply,U.norm_map,one_mul]

theorem matrix_injective : Function.Injective (matrix (K := K)) := by
  intro U W h
  exact DFunLike.ext U W (fun x => DFunLike.congr_fun h x)

def gap (U W : Turn K) := dist (matrix U) (matrix W)

theorem gap_nn (U W : Turn K) : 0 ≤ gap U W := dist_nonneg

theorem gap_zero : gap U W = 0 ↔ U = W := by
  rw [gap,dist_eq_zero,matrix_injective.eq_iff]

theorem gap_symm (U W : Turn K) : gap U W = gap W U := dist_comm _ _

theorem gap_triangle (U V W : Turn K) : gap U W ≤ gap U V + gap V W :=
  dist_triangle _ _ _

theorem gap_eval (U W : Turn K) (x : Space K) : ‖U x - W x‖ ≤ gap U W * ‖x‖ := by
  rw [gap,dist_eq_norm]
  exact (matrix U-matrix W).le_opNorm x

theorem gap_le {b : ℝ} (nn : 0 ≤ b) (all : ∀ x : Space K, ‖U x-W x‖ ≤ b*‖x‖) :
    gap U W ≤ b := by
  rw [gap,dist_eq_norm]
  exact ContinuousLinearMap.opNorm_le_bound _ nn all

theorem left_le (A U W : Turn K) : gap (A*U) (A*W) ≤ gap U W := by
  refine gap_le (gap_nn _ _) fun x => ?_
  change ‖A (U x) - A (W x)‖ ≤ _
  rw [←map_sub,A.norm_map]
  exact gap_eval _ _ _

theorem right_le (A U W : Turn K) : gap (U*A) (W*A) ≤ gap U W := by
  refine gap_le (gap_nn _ _) fun x => ?_
  simpa only [A.norm_map] using gap_eval U W (A x)

theorem left (A U W : Turn K) : gap (A*U) (A*W) = gap U W :=
  (left_le _ _ _).antisymm (by simpa only [inv_mul_cancel_left] using left_le A⁻¹ (A*U) (A*W))

theorem right (A U W : Turn K) : gap (U*A) (W*A) = gap U W :=
  (right_le _ _ _).antisymm (by simpa only [mul_inv_cancel_right] using right_le A⁻¹ (U*A) (W*A))

end Rotor
end CutOverlaps.Dictionary.MetricCode
end

/-! Small rotations, with conjugacy-invariant size and the normalized
first difference in the finite dimensional space of endomorphisms. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rotor
open Orbit
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

def step (U : Turn K) := gap U 1

def direction (U : Turn K) := (step U)⁻¹ • (matrix U - matrix 1)

theorem step_nn (U : Turn K) : 0 ≤ step U := gap_nn _ _

theorem step_eq : step U = 0 ↔ U = 1 := gap_zero

theorem step_eval (U : Turn K) (x : Space K) : ‖U x-x‖ ≤ step U * ‖x‖ :=
  gap_eval U 1 x

theorem step_product (U W : Turn K) : step (U*W) ≤ step U + step W := by
  have h := gap_triangle (U*W) W 1
  have e : gap (U*W) W = step U := by
    simpa only [one_mul] using right W U 1
  rw [e] at h
  exact h

theorem step_inverse (U : Turn K) : step U⁻¹ = step U := by
  have h := left U U⁻¹ 1
  rw [mul_inv_cancel,mul_one,gap_symm] at h
  exact h.symm

theorem step_conjugate (U W : Turn K) : step (U*W*U⁻¹) = step W := by
  have h := (right U⁻¹ (U*W) (U*1)).trans (left U W 1)
  rw [mul_one,mul_inv_cancel] at h
  exact h

theorem step_quotient (U W : Turn K) : step (U*W⁻¹) = gap U W := by
  simpa only [step,mul_inv_cancel] using right W⁻¹ U W

theorem direction_norm (pos : 0 < step U) : ‖direction U‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,←dist_eq_norm]
  exact inv_mul_cancel₀ pos.ne'

theorem change_eq (pos : 0 < step U) : step U • direction U = matrix U - matrix 1 :=
  smul_inv_smul₀ pos.ne' _

theorem delta (pos : 0 < step U) (x : Space K) :
    step U • direction U x = U x-x :=
  DFunLike.congr_fun (change_eq pos) x

end Rotor
end CutOverlaps.Dictionary.MetricCode
end

/-! A second-order remainder for iterating a near-identity rotation.
The linear estimate also records directions fixed in the limit. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rotor
open Orbit
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

theorem increment (U : Turn K) (x : Space K) (n : ℕ) :
    (U^(n+1)) x = (U^n) x + (U^n) (U x-x) := by
  rw [pow_succ,←map_add,show x+(U x-x) = U x by abel]
  rfl

theorem linear (U : Turn K) (x : Space K) (n : ℕ) :
    ‖(U^n) x - x‖ ≤ n * ‖U x-x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [increment,add_sub_right_comm,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ih ((U^n).norm_map _).le)

theorem quadratic (U : Turn K) (x : Space K) (n : ℕ) :
    ‖(U^n) x - (x + (n:ℝ) • (U x-x))‖ ≤ (n*step U)^2*‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [increment,Nat.cast_succ,add_smul,one_smul,←add_assoc x,
      add_sub_add_comm]
    have rem := (step_eval (U^n) (U x-x)).trans
      (mul_le_mul_of_nonneg_right (show step (U^n) ≤ n*step U from
        gap_le (mul_nonneg (Nat.cast_nonneg _) (step_nn _)) fun z =>
          (linear U z n).trans ((mul_le_mul_of_nonneg_left (step_eval U z)
            (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm))
        (norm_nonneg _))
    have add := (mul_le_mul_of_nonneg_left (step_eval U x)
      (mul_nonneg (Nat.cast_nonneg n) (step_nn U)))
    refine (norm_add_le _ _).trans ((add_le_add ih (rem.trans add)).trans ?_)
    have hp := step_nn U
    nlinarith only [show 0 ≤ (n+1:ℝ)*step U^2*‖x‖ by positivity]

theorem velocity (pos : 0 < step U) (x : Space K) (n : ℕ) :
    ‖(U^n) x-x‖ ≤ (n*step U)*‖direction U x‖ := by
  have h := linear U x n
  rwa [←delta pos x,norm_smul,Real.norm_of_nonneg pos.le,←mul_assoc] at h

theorem remainder (pos : 0 < step U) (x : Space K) (n : ℕ) :
    ‖(U^n) x - (x + (n*step U) • direction U x)‖ ≤ (n*step U)^2*‖x‖ := by
  rw [mul_smul,delta pos]
  exact quadratic U x n

end Rotor
end CutOverlaps.Dictionary.MetricCode
end

/-! The subspace fixed by a neighborhood of the identity.
In finite dimension the neighborhood can be chosen once for all vectors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rotor
open Orbit
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

def inert (H : Subgroup (Turn K)) : Plane K where
  carrier := {x | ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ H, step U < ε → U x = x}
  zero_mem' := ⟨1,zero_lt_one,fun U _ _ => map_zero U⟩
  add_mem' := by
    rintro x y ⟨a,pa,hx⟩ ⟨b,pb,hy⟩
    refine ⟨min a b,lt_min pa pb,fun U hu le => ?_⟩
    rw [map_add,hx U hu (lt_min_iff.mp le).1,hy U hu (lt_min_iff.mp le).2]
  smul_mem' := by
    rintro t x ⟨a,pa,hx⟩
    refine ⟨a,pa,fun U hu le => ?_⟩
    rw [map_smul,hx U hu le]

theorem fixed_iff : x ∈ inert H ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ H, step U < ε → U x = x :=
  Iff.rfl

theorem preserved (normal : ∀ W ∈ H, U⁻¹*W*U ∈ H) (hx : x ∈ inert H) :
    U x ∈ inert H := by
  obtain ⟨ε,pos,fixed⟩ := fixed_iff.mp hx
  refine ⟨ε,pos,fun W hw le => ?_⟩
  have h := fixed _ (normal W hw) (by
    simpa only [inv_inv] using (step_conjugate U⁻¹ W).trans_lt le)
  exact U.symm.injective (h.trans (U.symm_apply_apply _).symm)

theorem fixed_radius (H : Subgroup (Turn K)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ H, step U < ε → ∀ x ∈ inert H, U x = x := by
  let B := Module.finBasis ℝ ↥(inert H)
  have localBound (i) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ U ∈ H, step U < ε → U (B i) = (B i : Space K) := by
    obtain ⟨a,pos,fix⟩ := fixed_iff.mp (B i).property
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds pos)] with ε lt
    exact fun U h le => fix _ h (le.trans lt)
  obtain ⟨ε,all,pos⟩ := ((eventually_all.mpr localBound).and
    (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε)).exists
  refine ⟨ε,pos,fun U h le x hx => ?_⟩
  have same : U.toLinearEquiv.toLinearMap.comp (inert H).subtype = (inert H).subtype :=
    B.ext (fun i => all i U h le)
  exact DFunLike.congr_fun same ⟨x,hx⟩

end Rotor
end CutOverlaps.Dictionary.MetricCode
end

/-! Take a shortest representative modulo a point stabilizer.
The normalized differences of such representatives have a convergent subsequence. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rotor
open Orbit
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}

def compact (H : Subgroup (Turn K)) := IsCompact (matrix '' (H : Set (Turn K)))

structure Nearest (H : Subgroup (Turn K)) (x : Space K) (U : Turn K) : Prop where
  allowed : U ∈ H
  pos : 0 < step U
  minimal : ∀ W ∈ H, W x = x → step U ≤ gap U W

theorem closest (hc : compact H) (hx : x ∉ inert H) (pos : 0 < ε) :
    ∃ U, Nearest H x U ∧ step U < ε := by
  rw [fixed_iff] at hx
  push Not at hx
  obtain ⟨W,hw,small,move⟩ := hx ε pos
  have cl : IsClosed {Y : Endo K | Y x = W x} :=
    isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const
  have E := IsCompact.inter_right hc cl
  have mem : matrix W ∈ matrix '' (H : Set (Turn K)) ∩ {Y : Endo K | Y x = W x} :=
    ⟨mem_image_of_mem matrix hw,rfl⟩
  obtain ⟨_,⟨⟨U,hu,rfl⟩,same⟩,min⟩ := E.exists_isMinOn ⟨_,mem⟩
    (continuous_id.dist (continuous_const (y := matrix (1 : Turn K)))).continuousOn
  refine ⟨U,⟨hu,lt_of_le_of_ne (step_nn _) ?_,?_⟩,lt_of_le_of_lt (min mem) small⟩
  · intro eq
    have r := step_eq.mp eq.symm
    subst U
    exact move (Eq.symm (show x = W x from same))
  intro V hv fixes
  rw [←step_quotient]
  refine min (show matrix (U*V⁻¹) ∈ _ from
    ⟨mem_image_of_mem matrix (H.mul_mem hu (H.inv_mem hv)),?_⟩)
  change U (V.symm x) = W x
  rw [show V.symm x = x from (congrArg V.symm fixes).symm.trans (V.symm_apply_apply x)]
  exact same

structure Secants (H : Subgroup (Turn K)) (x : Space K)
    (u : ℕ → Turn K) (X : Endo K) : Prop where
  best : ∀ n, Nearest H x (u n)
  small : Tendsto (fun n => step (u n)) atTop (𝓝 0)
  turn : Tendsto (fun n => direction (u n)) atTop (𝓝 X)

theorem secants (hc : compact H) (hx : x ∉ inert H) :
    ∃ u X, Secants H x u X := by
  choose u best le using fun n : ℕ => closest hc hx
    (show 0 < 1/((n:ℝ)+1) by positivity)
  have small : Tendsto (fun n => step (u n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => step_nn _) (fun n => (le n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have bound (n) : direction (u n) ∈ Metric.closedBall (0 : Endo K) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,direction_norm (best n).pos]
  obtain ⟨X,_,a,incr,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  exact ⟨u ∘ a,X,fun n => best _,small.comp incr.tendsto_atTop,lim⟩

end Rotor
end CutOverlaps.Dictionary.MetricCode
end

/-! At each fixed time, a subsequential limit of powers gives a motion
with quadratic error. Its fixed space contains the kernel of the velocity. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rotor
open Orbit
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {u : ℕ → Turn K} (q : Secants H x u X)

def count (t : ℝ) (U : Turn K) := ⌊t / step U⌋₊

def follow (H : Subgroup (Turn K)) (X : Endo K) :=
  ∀ t : ℝ, 0 ≤ t → ∃ U ∈ H, ∀ y : Space K,
    ‖U y-y‖ ≤ t*‖X y‖ ∧ ‖U y - (y + t • X y)‖ ≤ t^2*‖y‖

theorem evaluate {v : ℕ → Endo K} (lim : Tendsto v atTop (𝓝 X)) (y : Space K) :
    Tendsto (fun i => v i y) atTop (𝓝 (X y)) := by
  have cont : Continuous (fun A : Endo K => A y) := continuous_id.clm_apply continuous_const
  exact (cont.tendsto _).comp lim

include q

theorem Secants.time (nn : 0 ≤ t) :
    Tendsto (fun n => count t (u n) * step (u n)) atTop (𝓝 t) := by
  have low := tendsto_const_nhds (x := t) |>.sub q.small
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds ?_ ?_
  · intro n
    have h := (div_lt_iff₀ (q.best n).pos).mp (Nat.lt_floor_add_one (t/step (u n)))
    exact sub_le_iff_le_add.mpr (by simpa only [count,add_mul,one_mul] using h.le)
  intro n
  exact (le_div_iff₀ (q.best n).pos).mp (Nat.floor_le (div_nonneg nn (step_nn _)))

theorem Secants.reach (hc : compact H) : follow H X := by
  intro t nn
  let v (n : ℕ) := u n ^ count t (u n)
  have inH (n : ℕ) : matrix (v n) ∈ matrix '' (H : Set (Turn K)) :=
    mem_image_of_mem _ (H.pow_mem (q.best n).allowed _)
  obtain ⟨_,⟨U,hu,rfl⟩,a,inc,lim⟩ := IsCompact.tendsto_subseq hc inH
  refine ⟨U,hu,fun y => ?_⟩
  have here := evaluate lim y
  have dt := (q.time nn).comp inc.tendsto_atTop
  have dy := (evaluate q.turn y).comp inc.tendsto_atTop
  have const : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
  exact ⟨le_of_tendsto_of_tendsto' (here.sub const).norm (dt.mul dy.norm)
    (fun n => velocity (q.best (a n)).pos y _),
    le_of_tendsto_of_tendsto' (here.sub (const.add (dt.smul dy))).norm
      ((dt.pow 2).mul_const ‖y‖) (fun n => remainder (q.best (a n)).pos y _)⟩

end Rotor
end CutOverlaps.Dictionary.MetricCode
end

/-! The limit cannot fix the selected point. Otherwise its time-step
representative would be a nearer point of the same stabilizer coset. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rotor
open Orbit
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {u : ℕ → Turn K} (q : Secants H x u X)

theorem close (pos : 0 < step W)
    (a : ∀ y, ‖U y - (y + step W • X y)‖ ≤ step W^2*‖y‖) :
    gap W U ≤ step W * (step W + ‖direction W - X‖) := by
  refine gap_le (by positivity) fun y => ?_
  let z := y + step W • X y
  have eq : W y-z = step W • (direction W - X) y := by
    rw [ContinuousLinearMap.sub_apply,smul_sub,delta pos]
    unfold z
    abel
  have one : ‖W y-z‖ ≤ step W*(‖direction W - X‖ * ‖y‖) := by
    rw [eq,norm_smul,Real.norm_of_nonneg pos.le]
    exact mul_le_mul_of_nonneg_left ((direction W-X).le_opNorm y) pos.le
  have two : ‖z-U y‖ ≤ step W^2*‖y‖ := by rw [norm_sub_rev]; exact a _
  exact (norm_sub_le_norm_sub_add_norm_sub (W y) z (U y)).trans
    ((add_le_add one two).trans_eq (by ring))

include q in
theorem Secants.awake (hc : compact H) : X x ≠ 0 := by
  intro dead
  have small := q.small.add (q.turn.sub_const X).norm
  rw [sub_self,norm_zero,add_zero] at small
  obtain ⟨n,near⟩ := (small.eventually_lt_const zero_lt_one).exists
  have best := q.best n
  obtain ⟨U,hu,h⟩ := q.reach hc (step (u n)) best.pos.le
  have fixes : U x = x := sub_eq_zero.mp (norm_le_zero_iff.mp (by
    simpa only [dead,norm_zero,mul_zero] using (h x).1))
  exact not_lt_of_ge (best.minimal U hu fixes) ((close best.pos
    (fun y => (h y).2)).trans_lt (mul_lt_of_lt_one_right best.pos near))

include q in
theorem Secants.asleep (hy : y ∈ inert H) : X y = 0 := by
  obtain ⟨ε,pos,all⟩ := fixed_iff.mp hy
  have lim := evaluate q.turn y
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [q.small.eventually_lt_const pos] with n hn
  simp only [direction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    matrix_apply,all _ (q.best n).allowed hn,LinearIsometryEquiv.coe_one,
    id_eq,sub_self,smul_zero]

def motion (H : Subgroup (Turn K)) (X : Endo K) :=
  follow H X ∧ ∀ y ∈ inert H, X y = 0

theorem moving (hc : compact H) (hx : x ∉ inert H) :
    ∃ X, motion H X ∧ X x ≠ 0 := by
  obtain ⟨u,X,q⟩ := secants hc hx
  exact ⟨X,⟨q.reach hc,fun _ h => q.asleep h⟩,q.awake hc⟩

end Rotor
end CutOverlaps.Dictionary.MetricCode
end

/-! Compactness supplies a positive speed on the entire visible
moving unit sphere, including the empty sphere. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rotor
open Orbit
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {V : Plane K}

def core (H : Subgroup (Turn K)) (V : Plane K) := (Vᗮ ⊓ inert H)ᗮ

theorem normal (H : Subgroup (Turn K)) (V : Plane K) :
    (core H V)ᗮ = Vᗮ ⊓ inert H := Submodule.orthogonal_orthogonal _

theorem below (H : Subgroup (Turn K)) (V : Plane K) : V ≤ core H V := by
  have le := Submodule.orthogonal_le (inf_le_left : Vᗮ ⊓ inert H ≤ Vᗮ)
  rwa [Submodule.orthogonal_orthogonal] at le

theorem active_mem (H : Subgroup (Turn K)) (hx : x ∈ Vᗮ) :
    active (core H V) x ∈ core H V ⊓ Vᗮ := by
  have he := (core H V)ᗮ.starProjection_apply_mem x
  change perpendicular (core H V) x ∈ (core H V)ᗮ at he
  rw [normal] at he
  refine ⟨?_,Vᗮ.sub_mem hx he.1⟩
  have eq : active (core H V) x = (core H V).starProjection x :=
    sub_eq_of_eq_add' (split_plane (core H V) x).symm
  rw [eq]
  exact (core H V).starProjection_apply_mem _

def uniform (H : Subgroup (Turn K)) (S : Set (Space K)) :=
  ∃ b : ℝ, 0 < b ∧ ∀ y ∈ S, ∃ X : Endo K, motion H X ∧ b ≤ ‖X y‖

theorem sphere (hc : compact H) (V : Plane K) :
    uniform H (Metric.sphere 0 1 ∩ (↑(core H V ⊓ Vᗮ) : Set (Space K))) := by
  have co := (isCompact_sphere (0 : Space K) 1).inter_right
    (core H V ⊓ Vᗮ).closed_of_finiteDimensional
  refine co.induction_on (p := uniform H) ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,fun _ h => (Set.notMem_empty _ h).elim⟩
  · rintro _ _ sub ⟨d,pd,all⟩
    exact ⟨d,pd,fun y h => all y (sub h)⟩
  · rintro _ _ ⟨d,pd,one⟩ ⟨e,pe,two⟩
    refine ⟨min d e,lt_min pd pe,?_⟩
    rintro y (hy|hy)
    · obtain ⟨X,hx,le⟩ := one y hy
      exact ⟨X,hx,(min_le_left _ _).trans le⟩
    obtain ⟨X,hx,le⟩ := two y hy
    exact ⟨X,hx,(min_le_right _ _).trans le⟩
  intro y hy
  have alive : y ∉ inert H := by
    intro f
    have h : y ∈ core H V ⊓ (core H V)ᗮ := by
      rw [normal]
      exact ⟨hy.2.1,hy.2.2,f⟩
    rw [Submodule.inf_orthogonal_eq_bot,Submodule.mem_bot] at h
    have ne := hy.1
    simp [h] at ne
  obtain ⟨X,m,nz⟩ := moving hc alive
  have pos := norm_pos_iff.mpr nz
  have near := X.continuous.norm.continuousAt.eventually
    (lt_mem_nhds (half_lt_self pos))
  exact ⟨{u | ‖X y‖/2 < ‖X u‖},mem_nhdsWithin_of_mem_nhds near,‖X y‖/2,half_pos pos,
    fun z hz => ⟨X,m,le_of_lt hz⟩⟩

end Rotor
end CutOverlaps.Dictionary.MetricCode
end

/-! Quantitative tangent vectors on the visible moving directions of any
compact orthogonal group. No manifold structure is required. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rotor
open Orbit
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {V : Plane K}

theorem speed (hc : compact H) (V : Plane K) : ∃ b : ℝ, 0 < b ∧
    ∀ x ∈ Vᗮ, 0 < ‖active (core H V) x‖ →
      ∃ X : Endo K, motion H X ∧ b*‖active (core H V) x‖ ≤ ‖X x‖ := by
  obtain ⟨b,pb,sph⟩ := sphere hc V
  refine ⟨b,pb,fun x hx pos => ?_⟩
  let z := active (core H V) x
  have pz : 0 < ‖z‖ := pos
  have u : ‖z‖⁻¹ • z ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pz).le,
      inv_mul_cancel₀ pz.ne']
  obtain ⟨X,m,le⟩ := sph _ ⟨u,(core H V ⊓ Vᗮ).smul_mem _ (active_mem H hx)⟩
  have hz := (core H V)ᗮ.starProjection_apply_mem x
  change perpendicular (core H V) x ∈ (core H V)ᗮ at hz
  rw [normal] at hz
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pz).le,
    le_inv_mul_iff₀ pz,mul_comm] at le
  have same : X z = X x := by
    unfold z Orbit.active
    rw [map_sub,m.2 _ hz.2,sub_zero]
  exact ⟨X,m,le.trans_eq (congrArg norm same)⟩

theorem tangent (hc : compact H) (V : Plane K) :
    Orbit.tangent V (core H V) (H : Set (Turn K)) := by
  intro D pd
  obtain ⟨b,pb,all⟩ := speed hc V
  refine ⟨b,pb,D,pd,fun x hx bound moving => ?_⟩
  obtain ⟨X,m,le⟩ := all x hx moving
  refine ⟨X x,le,fun t ht => ?_⟩
  obtain ⟨U,hu,ok⟩ := m.1 t ht.1
  refine ⟨U,hu,?_⟩
  rw [dist_comm,dist_eq_norm,mul_comm D,←pow_two]
  exact (ok x).2.trans (mul_le_mul_of_nonneg_left bound (sq_nonneg _))

end Rotor
end CutOverlaps.Dictionary.MetricCode
end
