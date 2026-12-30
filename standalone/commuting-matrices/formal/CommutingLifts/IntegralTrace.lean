module
public import CommutingLifts.Families

/-!
# Integral quadratic trace and its polarization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix

variable {R I : Type*} [CommRing R] [Fintype I]

/-- The unsymmetrized, integral commutator. -/
def commutator (X Y : Matrix I I R) := X * Y - Y * X

def equations (T : Triple I R) : Triple I R :=
  (commutator T.2.1 T.2.2, commutator T.2.2 T.1, commutator T.1 T.2.1)

def cross (A B X Y : Matrix I I R) := commutator A Y + commutator X B

/-- The linearized equations, in cyclic order. -/
def deriv (T V : Triple I R) : Triple I R :=
  (cross T.2.1 T.2.2 V.2.1 V.2.2, cross T.2.2 T.1 V.2.2 V.1,
    cross T.1 T.2.1 V.1 V.2.1)

/-- The coefficient of the second power of the parameter in the cubic
trace potential. This definition involves no division. -/
def quad (T V : Triple I R) : R := pair T (equations V)

lemma turn_trace (X Y Z : Matrix I I R) :
    trace (X * commutator Y Z) = trace (Z * commutator X Y) := by
  simp only [commutator,Matrix.mul_sub,trace_sub,← mul_assoc]
  rw [trace_mul_cycle X Y Z,← trace_mul_cycle Z Y X]

lemma pair_flip (X Y : Triple I R) : pair X Y = pair Y X := by
  unfold pair
  rw [trace_mul_comm X.1,trace_mul_comm X.2.1,trace_mul_comm X.2.2]

lemma deriv_flip (X Y : Triple I R) : deriv X Y = deriv Y X := by
  simp only [deriv,cross,add_comm]

lemma trilinear (T V W : Triple I R) :
    pair T (deriv V W) = pair W (deriv T V) := by
  simp only [pair,deriv,cross,Matrix.mul_add,trace_add]
  rw [turn_trace T.1 V.2.1 W.2.2,turn_trace T.2.1 V.2.2 W.1,turn_trace T.2.2 V.1 W.2.1,
    ← turn_trace W.2.1 V.2.2 T.1,← turn_trace W.2.2 V.1 T.2.1,← turn_trace W.1 V.2.1 T.2.2]
  ac_rfl

lemma quad_add (T V W : Triple I R) :
    quad T (V+W) = quad T V + quad T W + pair W (deriv T V) := by
  rw [← trilinear]
  simp only [quad,equations,pair,deriv,cross,commutator,Prod.fst_add,Prod.snd_add,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,trace_sub,trace_add]
  ring

lemma quad_smul (T V : Triple I R) (a : R) :
    quad T (a • V) = a^2 * quad T V := by
  simp only [quad,equations,pair,commutator,Prod.smul_fst,Prod.smul_snd,
    Matrix.mul_sub,trace_sub,smul_mul_assoc,mul_smul_comm,trace_smul,smul_eq_mul]
  ring

theorem hessian_self (T V : Triple I R) :
    pair V (deriv T V) = 2 * quad T V := by
  rw [← trilinear]
  simp only [pair,deriv,cross,quad,equations,Matrix.mul_add,trace_add]
  ring

lemma pair_zero (V : Triple I R) : pair V 0 = 0 := by simp [pair]

theorem quad_torsion {T V : Triple I R} (hv : deriv T V = 0) :
    2 * quad T V = 0 := by rw [← hessian_self,hv,pair_zero]

lemma quad_tangent_add {T V : Triple I R} (hv : deriv T V = 0) (W : Triple I R) :
    quad T (V+W) = quad T V + quad T W := by rw [quad_add,hv,pair_zero,add_zero]

/-- On a tangent vector, one of the three traces already suffices. -/
theorem quad_single {T V : Triple I R} (hv : deriv T V = 0) :
    quad T V = trace (T.1 * commutator V.2.1 V.2.2) := by
  have h : cross T.2.1 T.2.2 V.2.1 V.2.2 = 0 := congrArg Prod.fst hv
  have ht := congrArg (fun Z => trace (V.1 * Z)) h
  dsimp only [cross] at ht
  rw [Matrix.mul_add,trace_add,Matrix.mul_zero,trace_zero,← turn_trace T.2.1 V.2.2 V.1,
    turn_trace V.1 V.2.1 T.2.2] at ht
  simp only [quad,pair,equations,add_assoc,ht,add_zero]

lemma equations_zero {T : Triple I R} (ht : IsCommuting T) :
    equations T = 0 := by
  simp [equations,commutator,ht.1.eq,ht.2.1.eq,ht.2.2.eq]

/-- A lift from the dual numbers through the second order forces
vanishing of the arithmetic trace. -/
theorem quad_second {T V W : Triple I R} (ht : IsCommuting T)
    (hw : deriv T W + equations V = 0) : quad T V = 0 := by
  have hv : equations V = -deriv T W := eq_neg_of_add_eq_zero_left (by rw [add_comm,hw])
  have he : pair T (deriv T W) = 0 := by
    rw [trilinear]
    have hf : deriv T T = 0 := by
      simp [deriv,cross,commutator,ht.1.eq,ht.2.1.eq,ht.2.2.eq]
    rw [hf,pair_zero]
  have hp : pair T (-deriv T W) = -pair T (deriv T W) := by
    simp [pair]
    ac_rfl
  rw [quad,hv,hp,he,neg_zero]

end Jets

end
end CommutingLifts
