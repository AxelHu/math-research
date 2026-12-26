import CutOverlaps.RotationCovariance
import Mathlib.Analysis.Normed.Module.Normalize

/-! Attainment of the operator norm gives a fixed line of the regularized inverse. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

open NormedSpace

theorem unit_max (pos : 0 < ‖X‖) :
    ∃ x : Space K, ‖x‖ = 1 ∧ ‖X x‖ = ‖X‖ := by
  have ball := isCompact_closedBall (0 : Space K) 1
  obtain ⟨z,hz,hi⟩ := ball.exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩ X.continuous.norm.continuousOn
  have upper : ‖X‖ ≤ ‖X z‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hv' : normalize v ∈ Metric.closedBall (0 : Space K) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_normalize hv]
    have cv : ‖X (normalize v)‖ ≤ ‖X z‖ := hi hv'
    have a := mul_le_mul_of_nonneg_left cv (norm_nonneg v)
    rw [←Real.norm_of_nonneg (norm_nonneg v),←norm_smul,←map_smul,norm_smul_normalize,
      Real.norm_of_nonneg (norm_nonneg v),mul_comm] at a
    exact a
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  have one : ‖z‖ = 1 := hz.antisymm ((mul_le_mul_iff_right₀ pos).mp
    ((mul_one ‖X‖).trans_le (upper.trans (X.le_opNorm z))))
  exact ⟨z,one,le_antisymm ((X.le_opNorm z).trans_eq (by rw [one,mul_one])) upper⟩

def squareMap (X : Endo K) : Endo K := (ContinuousLinearMap.adjoint X)*X

theorem square_bound (X : Endo K) : ‖squareMap X‖ ≤ ‖X‖^2 := by
  unfold squareMap
  simpa only [LinearIsometryEquiv.norm_map,sq] using
    norm_mul_le (ContinuousLinearMap.adjoint X) X

theorem top_vector (pos : 0 < ‖X‖) :
    ∃ x : Space K, ‖x‖ = 1 ∧ squareMap X x = (‖X‖^2) • x := by
  obtain ⟨z,one,top⟩ := unit_max pos
  have bd : ‖squareMap X z‖ ≤ ‖X‖^2 := (ContinuousLinearMap.le_opNorm _ _).trans
    (by rw [one,mul_one];exact square_bound _)
  have test : ⟪z,squareMap X z⟫ = ‖X‖^2 := by
    change ⟪z,ContinuousLinearMap.adjoint X (X z)⟫ = _
    rw [ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq,top]
  refine ⟨z,one,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  have eq := norm_sub_sq_real (squareMap X z) (‖X‖^2 • z)
  rw [real_inner_smul_right,real_inner_comm,test,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
    one,mul_one] at eq
  nlinarith only [eq,pow_le_pow_left₀ (norm_nonneg _) bd 2]

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Orthogonal algebra and commutator norms in the real operator metric. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

theorem rot_cancel (U : Turn K) : Rotor.matrix U * Rotor.matrix U⁻¹ = 1 :=
  congrArg Rotor.matrix (mul_inv_cancel U)

theorem inv_cancel (U : Turn K) : Rotor.matrix U⁻¹ * Rotor.matrix U = 1 :=
  congrArg Rotor.matrix (inv_mul_cancel U)

theorem rot_left (U : Turn K) (X : Endo K) : ‖Rotor.matrix U * X‖ = ‖X‖ := by
  have h (A : Turn K) (Z : Endo K) : ‖Rotor.matrix A * Z‖ ≤ ‖Z‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (matrix_norm _))
  exact (h _ _).antisymm (by simpa only [←mul_assoc,inv_cancel,one_mul] using h U⁻¹ (Rotor.matrix U * X))

theorem rot_right (X : Endo K) (U : Turn K) : ‖X * Rotor.matrix U‖ = ‖X‖ := by
  have h (Z : Endo K) (A : Turn K) : ‖Z * Rotor.matrix A‖ ≤ ‖Z‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (matrix_norm _))
  exact (h _ _).antisymm (by simpa only [mul_assoc,rot_cancel,mul_one] using h (X * Rotor.matrix U) U⁻¹)

theorem flip (X : Endo K) (U : Turn K) :
    ‖X * Rotor.matrix U⁻¹ - Rotor.matrix U⁻¹ * X‖ = ‖X * Rotor.matrix U - Rotor.matrix U * X‖ := by
  rw [←rot_left U (X * Rotor.matrix U⁻¹ - Rotor.matrix U⁻¹ * X),mul_sub,←mul_assoc,
    ←mul_assoc,rot_cancel,one_mul,←rot_right (_ - _) U,sub_mul,mul_assoc,
    inv_cancel,mul_one,norm_sub_rev]

theorem matrix_adjoint (U : Turn K) :
    ContinuousLinearMap.adjoint (Rotor.matrix U) = Rotor.matrix U⁻¹ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,matrix_apply,matrix_apply]
  simpa using U.inner_map_map (U⁻¹ x) y

theorem expand (U V : Turn K) :
    squareMap (Rotor.matrix U - Rotor.matrix V) =
      1+1 - Rotor.matrix U⁻¹ * Rotor.matrix V - Rotor.matrix V⁻¹ * Rotor.matrix U := by
  rw [squareMap,map_sub,matrix_adjoint,matrix_adjoint,sub_mul,mul_sub,mul_sub,inv_cancel,inv_cancel]
  abel

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! The weighted peak radii tend to zero even when the target dimension varies. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

variable {j : ℕ → ℕ} {e : ∀ i, Peak H (Fin (j i))}

def Rapid (e : ∀ i, Peak H (Fin (j i))) : Prop :=
  ∀ i : ℕ, ((i:ℝ)+1)*((j i:ℝ)+1)^10 < (e i).L

theorem Rapid.radius (h : Rapid e) :
    Tendsto (fun i => (e i).radius) atTop (𝓝 0) ∧
    Tendsto (fun i => ((j i:ℝ)+1)^10 * (e i).radius) atTop (𝓝 0) := by
  have t := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
  rw [mul_zero] at t
  have bound (n : ℕ) : ((j n:ℝ)+1)^10 * (e n).radius ≤ 2 * (1/((n:ℝ)+1)) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < (n:ℝ)+1),mul_comm,
      ←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (h n).le (e n).positive.le).trans (e n).upper
  have a := squeeze_zero (fun i => mul_nonneg (by positivity) (e i).positive.le) bound t
  refine ⟨squeeze_zero (fun i => (e i).positive.le) (fun i => ?_) a,a⟩
  exact le_mul_of_one_le_left (e i).positive.le
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem Rapid.scales (h : Rapid e) :
    Tendsto (fun i => ((j i:ℝ)+1)^5 * √(4 * factor K * (e i).radius)) atTop (𝓝 0) := by
  have t := (h.radius.2.const_mul (4*factor K)).sqrt
  rw [mul_zero,Real.sqrt_zero] at t
  refine t.congr fun i => ?_
  rw [show 4 * factor K * (((j i:ℝ)+1)^10 * (e i).radius) =
      (((j i:ℝ)+1)^5)^2 * (4 * factor K * (e i).radius) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! A real resolvent with norm one. The argument uses no choice of a spectral basis. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

def shiftMap (X : Endo K) (ε : ℝ) : Endo K := (‖X‖^2+ε) • 1 - squareMap X

theorem coercive (X Z : Endo K) (pe : 0 < ε) :
    ε*‖Z‖ ≤ ‖shiftMap X ε * Z‖ := by
  rw [shiftMap,sub_mul,scale_left,one_mul]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖X‖^2+ε)]
  have upper := (norm_mul_le (squareMap X) Z).trans
    (mul_le_mul_of_nonneg_right (square_bound X) (norm_nonneg _))
  linarith

theorem invert (X : Endo K) (pe : 0 < ε) :
    ∃ P : Endo K, shiftMap X ε * P = ε • 1 ∧ P * shiftMap X ε = ε • 1 ∧ ‖P‖ ≤ 1 := by
  let L : Endo K →ₗ[ℝ] Endo K :=
    { toFun := fun Z => shiftMap X ε * Z
      map_add' := fun U V => mul_add _ U V
      map_smul' := fun a Z => scale_right a _ Z }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    have a := coercive X z pe
    change shiftMap X ε * z = 0 at hz
    rw [hz,norm_zero] at a
    exact norm_eq_zero.mp ((nonpos_of_mul_nonpos_right a pe).antisymm (norm_nonneg z))
  obtain ⟨P,eq⟩ := (LinearMap.injective_iff_surjective.mp inj) (ε • 1)
  change shiftMap X ε * P = ε • 1 at eq
  refine ⟨P,eq,inj ?_,?_⟩
  · change shiftMap X ε * (P * shiftMap X ε) = shiftMap X ε * (ε • 1)
    rw [←mul_assoc,eq,scale_left,scale_right,mul_one,one_mul]
  have a := coercive X P pe
  rw [eq,norm_smul,Real.norm_of_nonneg pe.le] at a
  exact ((mul_le_mul_iff_right₀ pe).mp a).trans (matrix_norm 1)

theorem filter_map (pos : 0 < ‖X‖) (pe : 0 < ε) :
    ∃ P : Endo K, shiftMap X ε * P = ε • 1 ∧ P * shiftMap X ε = ε • 1 ∧ ‖P‖ = 1 := by
  obtain ⟨P,l,r,bd⟩ := invert X pe
  obtain ⟨w,one,top⟩ := top_vector pos
  have fixed : shiftMap X ε w = ε • w := by
    simp only [shiftMap,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,top,add_smul,add_sub_cancel_left]
  have v : ε • P w = ε • w := by
    have z : P (shiftMap X ε w) = ε • w := DFunLike.congr_fun r w
    rwa [fixed,map_smul] at z
  have h := P.le_opNorm w
  rw [smul_right_injective _ pe.ne' v,one,mul_one] at h
  exact ⟨P,l,r,bd.antisymm h⟩

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Column pairing, conjugation invariance and comparison with the operator norm. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

def pair (X Y : Endo K) : ℝ :=
  ∑ i, ⟪X (EuclideanSpace.basisFun K ℝ i),Y (EuclideanSpace.basisFun K ℝ i)⟫

theorem self_pair (X : Endo K) : pair X X = energy X := by
  simp only [pair,energy,real_inner_self_eq_norm_sq]

theorem symmetry (X Y : Endo K) : pair X Y = pair Y X :=
  Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

theorem pair_add (X Y Z : Endo K) : pair X (Y+Z) = pair X Y + pair X Z := by
  simp only [pair,ContinuousLinearMap.add_apply,inner_add_right,Finset.sum_add_distrib]

theorem pair_sub (X Y Z : Endo K) : pair X (Y-Z) = pair X Y - pair X Z := by
  simp only [pair,ContinuousLinearMap.sub_apply,inner_sub_right,Finset.sum_sub_distrib]

theorem pair_scale (X Y : Endo K) (t : ℝ) : pair X (t • Y) = t * pair X Y := by
  simp only [pair,ContinuousLinearMap.smul_apply,real_inner_smul_right,Finset.mul_sum]

theorem polarization (X Y : Endo K) : energy (X+Y) = energy X + energy Y + 2 * pair X Y := by
  rw [←self_pair,pair_add,symmetry (X+Y) X,symmetry (X+Y) Y,pair_add,pair_add,
    self_pair,self_pair,symmetry Y X]
  ring

theorem simultaneous (U : Turn K) (X Y : Endo K) :
    pair (rotate U X) (rotate U Y) = pair X Y := by
  have e := energy_rotate U (X+Y)
  have split : rotate U (X+Y) = rotate U X + rotate U Y := by
    rw [rotate,mul_add,add_mul];rfl
  rw [split,polarization,polarization X Y,energy_rotate,energy_rotate] at e
  linarith only [e]

theorem abs_pair (X Y : Endo K) :
    |pair X Y| ≤ (Fintype.card K:ℝ)*‖X‖*‖Y‖ := by
  let b := EuclideanSpace.basisFun K ℝ
  have u (i : K) (Z : Endo K) : ‖Z (b i)‖ ≤ ‖Z‖ := by
    simpa only [b.norm_eq_one,mul_one] using Z.le_opNorm (b i)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => ‖X‖ * ‖Y‖)
    (fun i _ => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (u i X) (u i Y) (norm_nonneg _) (norm_nonneg _)))) ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc,le_refl]

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Commuting an orthogonal map past the regularized inverse costs at most twice the original commutator divided by the resolution. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

theorem switch_square (U V : Turn K) :
    ‖squareMap (Rotor.matrix U - Rotor.matrix V) * Rotor.matrix U -
      Rotor.matrix U * squareMap (Rotor.matrix U - Rotor.matrix V)‖ ≤
      2 * dist (U*V) (V*U) := by
  let A := Rotor.matrix U
  let B := Rotor.matrix V
  let C := Rotor.matrix U⁻¹
  let D := Rotor.matrix V⁻¹
  have eq : squareMap (A-B)*A - A*squareMap (A-B) =
      C * (A * B - B * A) + (A * D - D * A) * A := by
    have c : C * A = 1 := inv_cancel _
    have d : A * C = 1 := rot_cancel _
    rw [expand]
    change (1+1-C*B-D*A)*A - A*(1+1-C*B-D*A) = _
    simp only [sub_mul,mul_sub,mul_add,add_mul,←mul_assoc,c,d,mul_one,one_mul]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [rot_left,rot_right,flip,two_mul]
  change _ ≤ Rotor.gap (U*V) (V*U) + Rotor.gap (U*V) (V*U)
  rw [Rotor.gap,dist_eq_norm]
  exact le_of_eq rfl

theorem filter_switch (U V : Turn K) {P : Endo K}
    (pe : 0 < ε) (pn : ‖P‖ = 1)
    (left : shiftMap (Rotor.matrix U - Rotor.matrix V) ε * P = ε • 1) :
    ε * ‖P * Rotor.matrix U - Rotor.matrix U * P‖ ≤ 2 * dist (U*V) (V*U) := by
  let A := Rotor.matrix U
  let X := A - Rotor.matrix V
  have comm : shiftMap X ε * (P*A-A*P) = (squareMap X*A-A*squareMap X)*P := by
    rw [mul_sub,←mul_assoc,left,scale_left,one_mul]
    have z := congrArg (fun Z : Endo K => A*Z) left
    change A * (shiftMap X ε * P) = A * (ε • 1) at z
    rw [scale_right,mul_one] at z
    rw [←z]
    unfold shiftMap
    simp only [sub_mul,mul_sub,scale_left,scale_right,one_mul,←mul_assoc]
    abel
  refine (coercive X (P*A-A*P) pe).trans ?_
  rw [comm]
  exact (norm_mul_le _ _).trans (by rw [pn,mul_one];exact switch_square U V)

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! A unit operator has column energy at least one, in an operator space of dimension j squared. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

theorem self_lower (h : ‖X‖ = 1) : 1 ≤ pair X X := by
  obtain ⟨z,unit,top⟩ := unit_max (by rw [h];exact zero_lt_one : 0 < ‖X‖)
  let e := EuclideanSpace.basisFun K ℝ
  have eq : ∑ i, ‖⟪X z,e i⟫‖^2 = 1 :=
    (e.sum_sq_norm_inner_left _).trans (by rw [top,h,one_pow])
  have adj : energy X = energy (ContinuousLinearMap.adjoint X) := energy_basis X e
  rw [self_pair,adj,←eq,energy]
  apply Finset.sum_le_sum
  intro i _
  rw [←ContinuousLinearMap.adjoint_inner_right,Real.norm_eq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [unit,one_mul] using abs_real_inner_le_norm z (ContinuousLinearMap.adjoint X (e i))

theorem matrix_rank (K : Type*) [Fintype K] :
    finrank ℝ (Endo K) = (Fintype.card K)^2 := by
  let e : (Space K →ₗ[ℝ] Space K) ≃ₗ[ℝ] Endo K := LinearMap.toContinuousLinearMap
  rw [←e.finrank_eq,finrank_linearMap ℝ ℝ,finrank_euclideanSpace,sq]

theorem apply_sum {I : Type*} [Fintype I] (X : Endo K) (F : I → Endo K) (f : I → ℝ) :
    pair X (∑ i, f i • F i) = ∑ i, f i * pair X (F i) := by
  let L : Endo K →ₗ[ℝ] ℝ :=
    { toFun := pair X
      map_add' := pair_add X
      map_smul' := fun t Y => pair_scale X Y t }
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun i _ => pair_scale _ _ _)

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! A family of distinct approximate spectral values gives a diagonally dominant column pairing. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

theorem independent {n : ℕ} {Y : Fin n → Endo K} (unit : ∀ i, ‖Y i‖ = 1)
    (small : ∀ i j, i ≠ j → (n:ℝ)*|pair (Y i) (Y j)| ≤ 1/2) :
    LinearIndependent ℝ Y := by
  rw [Fintype.linearIndependent_iff]
  intro f eq k
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun r => |f r|)
    ⟨k,Finset.mem_univ _⟩
  have same : ∑ j, f j * pair (Y i) (Y j) = 0 := by
    rw [←apply_sum,eq]
    simp [pair]
  let b := pair (Y i) (Y i)
  let err := fun j => f j * pair (Y i) (Y j) - if i=j then f i*b else 0
  have sum : ∑ j, err j = -(f i*b) := by
    simp only [err,Finset.sum_sub_distrib,same]
    simp
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  have term (j : Fin n) : |err j| ≤ |f i| / 2 / n := by
    by_cases e : i=j
    · subst j; simp only [err,if_true,b,sub_self,abs_zero]; positivity
    rw [show err j = f j * pair (Y i) (Y j) by simp [err,e],abs_mul,le_div_iff₀ np]
    calc
      _ = |f j| * ((n:ℝ)*|pair (Y i) (Y j)|) := by ring
      _ ≤ |f i| * (1/2) := mul_le_mul (hi _ (Finset.mem_univ _)) (small i j e)
        (by positivity) (by positivity)
      _ = _ := by ring
  have tot : |∑ j, err j| ≤ |f i|/2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (Finset.sum_le_sum fun j _ => term j)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ np.ne']
  rw [sum,abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ b from zero_le_one.trans (self_lower (unit i)))] at tot
  have last := (le_mul_of_one_le_right (abs_nonneg (f i)) (self_lower (unit i))).trans tot
  exact abs_nonpos_iff.mp ((hi k (Finset.mem_univ _)).trans (by linarith))

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! The symmetric second difference of conjugation separates approximate eigenvectors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

def difference (U : Turn K) (X : Endo K) := X + X - rotate U X - rotate U⁻¹ X

theorem transpose_rotate (U : Turn K) (X Y : Endo K) :
    pair X (rotate U Y) = pair (rotate U⁻¹ X) Y := by
  have rev : rotate U (rotate U⁻¹ X) = X := by
    simp only [rotate,inv_inv,←mul_assoc,rot_cancel,one_mul]
    rw [mul_assoc,rot_cancel,mul_one]
  exact (congrArg (fun Z => pair Z (rotate U Y)) rev).symm.trans (simultaneous U _ _)

theorem symmetric (U : Turn K) (X Y : Endo K) :
    pair X (difference U Y) = pair Y (difference U X) := by
  simp only [difference,pair_sub,pair_add]
  rw [symmetry Y X,transpose_rotate U X Y,transpose_rotate U⁻¹ X Y,inv_inv,
    symmetry (rotate U⁻¹ X),symmetry (rotate U X)]
  abel

theorem separate (U : Turn K) (nx : ‖X‖ = 1) (ny : ‖Y‖ = 1)
    (ax : ‖difference U X - t • X‖ ≤ ε) (ay : ‖difference U Y - b • Y‖ ≤ ε) :
    |t-b| * |pair X Y| ≤ 2 * (Fintype.card K:ℝ) * ε := by
  have eq : (t-b)*pair X Y =
      pair X (difference U Y - b • Y) - pair Y (difference U X - t • X) := by
    rw [pair_sub,pair_sub,pair_scale,pair_scale,symmetry Y X,symmetric U Y X]
    ring
  rw [←abs_mul,eq]
  refine (abs_sub _ _).trans ((add_le_add (abs_pair _ _) (abs_pair _ _)).trans ?_)
  rw [ny,nx,mul_one,two_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ay (by positivity))
    (mul_le_mul_of_nonneg_left ax (by positivity))

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! A progression of separated approximate eigenvalues cannot outnumber the real matrix entries. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

def pitch (K : Type*) [Fintype K] (n : ℕ) (ε : ℝ) :=
  (28 * (n:ℝ) * (Fintype.card K:ℝ) + 1) * ε

theorem spacing {n : ℕ} (i j : Fin n) (ne : i ≠ j) (p : ℝ) (hp : 0 < p) :
    p ≤ |((i.val:ℝ)+1)*p - ((j.val:ℝ)+1)*p| := by
  rw [←sub_mul,abs_mul,abs_of_pos hp]
  apply le_mul_of_one_le_left hp.le
  rcases lt_or_gt_of_ne ne with a|a
  · have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt a
    exact le_trans (by linarith) (neg_le_abs _)
  have l : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt a
  exact le_trans (by linarith) (le_abs_self _)

theorem grid_rank {n : ℕ} {F : Fin n → Endo K} (U : Turn K)
    (pe : 0 < ε) (unit : ∀ i, ‖F i‖ = 1)
    (good : ∀ i, ‖difference U (F i) - (((i.val:ℝ)+1)*pitch K n ε) • F i‖ ≤ 7*ε) :
    n ≤ (Fintype.card K)^2 := by
  have hp : 0 < pitch K n ε := by unfold pitch; positivity
  have free : LinearIndependent ℝ F := by
    apply independent unit
    intro i j ne
    have cross := separate U (unit i) (unit j) (good i) (good j)
    have v := (mul_le_mul_of_nonneg_right (spacing i j ne _ hp) (abs_nonneg _)).trans cross
    apply (mul_le_mul_iff_right₀ hp).mp
    have e : (28 * (n:ℝ) * (Fintype.card K:ℝ) * ε) ≤ pitch K n ε := by
      unfold pitch
      linarith
    have t := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) n)
    linarith only [t,e]
  simpa only [Fintype.card_fin,matrix_rank] using free.fintype_card_le_finrank

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Transferring a product to a conjugacy orbit introduces a single commutator error. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

theorem transport (e : V = W*U*W⁻¹) :
    ‖difference U (Rotor.matrix W) -
      squareMap (Rotor.matrix U - Rotor.matrix V) * Rotor.matrix W‖ =
      dist (U*V) (V*U) := by
  have a : Rotor.matrix V * Rotor.matrix W = Rotor.matrix W * Rotor.matrix U :=
    congrArg Rotor.matrix (show V * W = W * U by rw [e,inv_mul_cancel_right])
  have b : Rotor.matrix V⁻¹ * Rotor.matrix W = Rotor.matrix W * Rotor.matrix U⁻¹ :=
    congrArg Rotor.matrix (show V⁻¹ * W = W * U⁻¹ by rw [e];group)
  have c : difference U (Rotor.matrix W) -
      squareMap (Rotor.matrix U - Rotor.matrix V) * Rotor.matrix W =
      (Rotor.matrix V⁻¹ * Rotor.matrix U - Rotor.matrix U * Rotor.matrix V⁻¹) * Rotor.matrix W := by
    rw [expand]
    simp only [difference,rotate,inv_inv,sub_mul,add_mul,one_mul,mul_assoc,a,b]
    abel
  rw [c,rot_right,norm_sub_rev,flip]
  change _ = Rotor.gap (U*V) (V*U)
  rw [Rotor.gap,dist_eq_norm]
  rfl

theorem perturb (U W : Turn K) (P : Endo K) :
    ‖difference U (P * Rotor.matrix W) - P * difference U (Rotor.matrix W)‖ ≤
      2 * ‖P * Rotor.matrix U - Rotor.matrix U * P‖ := by
  have eq : difference U (P * Rotor.matrix W) - P * difference U (Rotor.matrix W) =
      (P * Rotor.matrix U - Rotor.matrix U * P)*Rotor.matrix W*Rotor.matrix U⁻¹ +
      (P * Rotor.matrix U⁻¹ - Rotor.matrix U⁻¹ * P)*Rotor.matrix W*Rotor.matrix U := by
    simp only [difference,rotate,inv_inv,mul_add,mul_sub,sub_mul,mul_assoc]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  simp only [rot_right,flip,two_mul,le_rfl]

theorem residual {P : Endo K} (pe : 0 < ε) (pn : ‖P‖ = 1)
    (right : P * shiftMap X ε = ε • 1) :
    ‖P * squareMap X - (‖X‖^2) • P‖ ≤ 2 * ε := by
  have eq : P * squareMap X - (‖X‖^2) • P = ε • (P - 1) := by
    rw [shiftMap,mul_sub,scale_right,mul_one,add_smul (‖X‖^2) ε P] at right
    rw [smul_sub ε P (1:Endo K),←right]
    abel
  rw [eq,norm_smul,Real.norm_of_nonneg pe.le,mul_comm]
  apply mul_le_mul_of_nonneg_right _ pe.le
  exact (norm_sub_le _ _).trans (by
    rw [pn]
    have m : ‖(1:Endo K)‖ ≤ 1 := matrix_norm 1
    linarith)

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Each squared orbit distance is a spectral value up to seven times the resolution. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

theorem approximate (U W : Turn K) (pe : 0 < ε) (le : ε ≤ 1)
    (v : V = W*U*W⁻¹) (pos : 0 < dist U V) (tiny : dist (U*V) (V*U) ≤ ε^2) :
    ∃ Y : Endo K, ‖Y‖ = 1 ∧ ‖difference U Y - (dist U V ^ 2) • Y‖ ≤ 7*ε := by
  let X := Rotor.matrix U - Rotor.matrix V
  have eq : dist U V = ‖X‖ := dist_eq_norm (Rotor.matrix U) (Rotor.matrix V)
  obtain ⟨P,l,r,pn⟩ := filter_map (pos.trans_eq eq) pe
  have com : ‖P * Rotor.matrix U - Rotor.matrix U * P‖ ≤ 2*ε := by
    apply (mul_le_mul_iff_right₀ pe).mp
    exact (filter_switch U V pe pn l).trans (by linarith)
  let B := Rotor.matrix W
  refine ⟨P * B,(rot_right _ W).trans pn,?_⟩
  rw [eq]
  have dec : difference U (P*B) - (‖X‖^2) • (P*B) =
      difference U (P*B) - P*difference U B + P*(difference U B - squareMap X * B) +
      (P*squareMap X - (‖X‖^2) • P)*B := by
    rw [sub_mul,scale_left,mul_sub,mul_assoc]
    abel
  have c : ‖P * (difference U B - squareMap X * B)‖ ≤ ε :=
    (norm_mul_le _ _).trans (by
      rw [pn,one_mul,transport v]
      exact tiny.trans (by nlinarith))
  have a := (perturb U W P).trans (mul_le_mul_of_nonneg_left com (by norm_num))
  rw [dec]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [rot_right]
  exact (add_le_add (add_le_add a c) (residual pe pn r)).trans (by linarith)

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! A connected family of nearly commuting conjugates has polynomially bounded diameter. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

theorem slow_orbit [PreconnectedSpace H] (ρ : H →* Turn J) (co : Continuous ρ)
    (U : Turn J) (pe : 0 < ε) (le : ε ≤ 1)
    (tiny : ∀ w : H, dist (U*(ρ w*U*(ρ w)⁻¹)) ((ρ w*U*(ρ w)⁻¹)*U) ≤ ε^2)
    (h : H) : dist U (ρ h*U*(ρ h)⁻¹)^2 ≤ 29*((Fintype.card J:ℝ)+1)^5 * ε := by
  let n := (Fintype.card J + 1)^2
  have dim : (Fintype.card J)^2 < n := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  let F := fun w : H => dist U (ρ w*U*(ρ w)⁻¹)^2
  have c : Continuous F :=
    (continuous_const.dist ((co.mul continuous_const).mul co.inv)).pow _
  have first : F 1 = 0 := by simp [F]
  let p := pitch J n ε
  have hp : 0 < p := by unfold p pitch; positivity
  have limit : F h < n*p := by
    by_contra! large
    have each (i : Fin n) : ∃ X : Endo J, ‖X‖ = 1 ∧
        ‖difference U X - (((i.val:ℝ)+1)*p) • X‖ ≤ 7*ε := by
      have ip : 0 < ((i.val:ℝ)+1)*p := by positivity
      have bound : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
      obtain ⟨w,eq⟩ := intermediate_value_univ 1 h c
        (show ((i.val:ℝ)+1)*p ∈ Icc (F 1) (F h) from
          ⟨(first.trans_lt ip).le,(mul_le_mul_of_nonneg_right bound hp.le).trans large⟩)
      have pos : 0 < dist U (ρ w*U*(ρ w)⁻¹) := by
        have high : 0 < F w := ip.trans_eq eq.symm
        exact lt_of_le_of_ne dist_nonneg (fun zero => by simp [F,←zero] at high)
      rw [←eq]
      exact approximate U (ρ w) pe le rfl pos (tiny w)
    choose X unit good using each
    exact (not_le.mpr dim) (grid_rank U pe unit good)
  refine limit.le.trans ?_
  unfold p pitch n
  push_cast
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ pe.le
  have z : 0 ≤ (Fintype.card J:ℝ) := Nat.cast_nonneg _
  set a := (Fintype.card J:ℝ)
  have law : (a+1)^2*(28*(a+1)^2*a+1) ≤ (a+1)^2*(29*(a+1)^3) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [show 0 ≤ a^3 by positivity]
  exact law.trans_eq (by ring)

end Speed
end CutOverlaps.Dictionary.MetricCode
end
