import CutOverlaps.SpeedsFrequencies
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The adjoint relation and the scalar limit that removes a fixed change-of-basis constant. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem skew_star (h : Y ∈ Gauge.tangent (⊤ : Subgroup (Turn J))) :
    star Y = -Y := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply DFunLike.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.neg_apply,inner_neg_left,
    Infinitesimal.skew h,neg_neg]

theorem remove_loss {x y c : ℝ} (nn : 0 ≤ y)
    (h : ∀ n : ℕ, x ^ 2 ^ n ≤ c * y ^ 2 ^ n) : x ≤ y := by
  by_contra! lt
  have p := nn.trans_lt lt
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg nn p.le)
    ((div_lt_one p).mpr lt)).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have z := l.const_mul c
  rw [mul_zero] at z
  refine one_pos.not_ge (ge_of_tendsto z ?_)
  filter_upwards with n
  change 1 ≤ c * (y/x) ^ 2 ^ n
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos p _),one_mul]
  exact h n

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! Real orthogonal infinitesimal generators become skew-Hermitian matrices after scalar extension. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

def standard (J : Type*) [Fintype J] : OrthonormalBasis J ℝ (Space J) :=
  EuclideanSpace.basisFun J ℝ

def real_matrix (A : Endo J) : Matrix J J ℝ :=
  LinearMap.toMatrix (standard J).toBasis (standard J).toBasis A.toLinearMap

theorem real_entry (A : Endo J) (i j : J) :
    real_matrix A i j = ⟪standard J i,A (standard J j)⟫ := by
  rw [real_matrix,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
  rfl

def complexify (J : Type*) [Fintype J] : Endo J →ₗ[ℝ] Matrix J J ℂ where
  toFun A := Complex.ofRealHom.mapMatrix (real_matrix A)
  map_add' := by
    intro A B
    ext i j : 1
    change ((real_matrix (A+B) i j : ℝ):ℂ) = ((real_matrix A i j : ℝ):ℂ) + ↑(real_matrix B i j)
    rw [real_entry,real_entry,real_entry,ContinuousLinearMap.add_apply,inner_add_right,Complex.ofReal_add]
  map_smul' := by
    intro r A
    ext i j : 1
    change ((real_matrix (r • A) i j : ℝ):ℂ) = r • ((real_matrix A i j : ℝ):ℂ)
    rw [real_entry,real_entry,ContinuousLinearMap.smul_apply,inner_smul_right,
      Complex.ofReal_mul,Complex.real_smul]

theorem complex_faithful : Function.Injective (complexify J) := by
  intro A B h
  have eq : real_matrix A = real_matrix B := by
    ext i j
    exact Complex.ofReal_injective (congrArg (fun M : Matrix J J ℂ => M i j) h)
  have e : A.toLinearMap = B.toLinearMap :=
    (LinearMap.toMatrix (standard J).toBasis (standard J).toBasis).injective eq
  exact DFunLike.ext _ _ fun x => LinearMap.congr_fun e x

theorem complex_product (A B : Endo J) :
    complexify J (A*B) = complexify J A * complexify J B := by
  have e : real_matrix (A*B) = real_matrix A * real_matrix B :=
    LinearMap.toMatrix_mul _ A.toLinearMap B.toLinearMap
  exact (congrArg Complex.ofRealHom.mapMatrix e).trans (map_mul _ _ _)

theorem hermitian (h : Y ∈ Gauge.tangent (⊤ : Subgroup (Turn J))) :
    (Complex.I • complexify J Y).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change star (Complex.I * (real_matrix Y j i : ℂ)) = Complex.I * (real_matrix Y i j : ℂ)
  have e : real_matrix Y j i = - real_matrix Y i j := by
    rw [real_entry,real_entry,real_inner_comm,Infinitesimal.skew h]
  rw [e,Complex.ofReal_neg,star_mul',star_neg,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_I,neg_mul_neg]

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! Purely imaginary scalar frequencies give the usual chord on the unit circle. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

def arcChord (t : ℝ) := 2 * Real.sin (t/2)

theorem arc_nonneg {t : ℝ} (n : 0 ≤ t) (b : t ≤ Real.pi) : 0 ≤ arcChord t := by
  unfold arcChord
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))

theorem arc_mono {s t : ℝ} (n : 0 ≤ s) (b : t ≤ Real.pi) (a : s ≤ t) :
    arcChord s ≤ arcChord t := by
  unfold arcChord
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith) (by linarith)) (by norm_num)

theorem pure_chord {z : ℂ} (im : ∃ r : ℝ, z = Complex.I * ↑r) (b : ‖z‖ ≤ Real.pi) :
    ‖exp z - 1‖ = arcChord ‖z‖ := by
  obtain ⟨r,rfl⟩ := im
  have nn := arc_nonneg (norm_nonneg _) b
  rw [←Complex.exp_eq_exp_ℂ,Complex.norm_exp_I_mul_ofReal_sub_one,
    norm_mul Complex.I,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs r]
  rw [norm_mul Complex.I,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs r] at nn
  rcases le_total 0 r with p|p
  · rw [abs_of_nonneg p] at nn ⊢
    exact Real.norm_of_nonneg nn
  rw [abs_of_nonpos p] at nn ⊢
  unfold arcChord at nn ⊢
  rw [neg_div,Real.sin_neg,mul_neg] at nn ⊢
  exact Real.norm_of_nonpos (neg_nonneg.mp nn)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The dyadic norm identity applies both to a skew-adjoint generator and to the displacement of its exponential. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem normal_powers {E : Type*} [NormedRing E] [StarRing E] [CStarRing E] {x : E}
    (normal : Commute (star x) x) (n : ℕ) : ‖x ^ 2 ^ n‖ = ‖x‖ ^ 2 ^ n := by
  have h := (IsSelfAdjoint.star_mul_self x).norm_pow_two_pow n
  rw [normal.mul_pow,←star_pow,CStarRing.norm_star_mul_self,
    CStarRing.norm_star_mul_self,mul_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp (by rwa [sq,sq])

theorem normal_exp {E : Type*} [NormedRing E] [StarRing E] [ContinuousStar E] [Algebra ℚ E]
    {x : E} (neg : star x = -x) : Commute (star (exp x - 1)) (exp x - 1) := by
  rw [star_sub,star_one,star_exp,neg]
  have h : Commute (-x) x := (Commute.refl x).neg_left
  exact (h.exp_left.exp_right.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! A common multiplicative coordinate map diagonalizes one chosen generator. It need not be isometric. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem change_basis (A : Matrix J J ℂ) (h : (Complex.I • A).IsHermitian) :
    ∃ U : Matrix J J ℂ ≃ₐ[ℂ] Matrix J J ℂ, ∃ d : J → ℂ, U A = Matrix.diagonal d ∧
      ∀ i, ∃ r : ℝ, d i = Complex.I * ↑r := by
  let U := (Unitary.conjStarAlgAut ℂ (Matrix J J ℂ) (star h.eigenvectorUnitary)).toAlgEquiv
  let a : J → ℂ := RCLike.ofReal ∘ h.eigenvalues
  have e : U (Complex.I • A) = Matrix.diagonal a :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  rw [map_smul] at e
  refine ⟨U,Complex.I⁻¹ • a,?_,?_⟩
  · rw [Matrix.diagonal_smul,←e,inv_smul_smul₀ Complex.I_ne_zero]
  intro i
  refine ⟨-h.eigenvalues i,?_⟩
  change Complex.I⁻¹ * (h.eigenvalues i : ℂ) = _
  rw [Complex.inv_I,Complex.ofReal_neg,neg_mul,mul_neg]

theorem complex_unit : complexify J 1 = 1 := by
  have e : real_matrix (1:Endo J) = 1 := LinearMap.toMatrix_one (standard J).toBasis
  exact (congrArg Complex.ofRealHom.mapMatrix e).trans (map_one _)

theorem diagonalize (h : Y ∈ Gauge.tangent (⊤ : Subgroup (Turn J))) :
    ∃ F : Endo J →ₗ[ℝ] Matrix J J ℂ, Function.Injective F ∧
      (∀ A B, F (A * B) = F A * F B) ∧ F 1 = 1 ∧
      ∃ d : J → ℂ, F Y = Matrix.diagonal d ∧ ∀ i, ∃ r : ℝ, d i = Complex.I * ↑r := by
  obtain ⟨U,d,e,p⟩ := change_basis _ (hermitian h)
  have smul (r : ℝ) (M : Matrix J J ℂ) : r • M = (r:ℂ) • M := by
    ext i j : 1
    exact Complex.real_smul
  let V : Matrix J J ℂ →ₗ[ℝ] Matrix J J ℂ :=
    { toFun := U
      map_add' := map_add U
      map_smul' := fun r M => by
        change U (r • M) = r • U M
        rw [smul,smul,map_smul] }
  have unit : U (complexify J 1) = 1 := by rw [complex_unit,map_one]
  refine ⟨V.comp (complexify J),U.injective.comp complex_faithful,?_,unit,d,e,p⟩
  intro A B
  change U (complexify J (A*B)) = U (complexify J A) * U (complexify J B)
  rw [complex_product,map_mul]

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! A multiplicative embedding controls positive powers up to one fixed constant, without a choice of invariant inner product on matrix coordinates. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

open scoped Matrix.Norms.Elementwise

theorem domination {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (inj : Function.Injective L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ C * ‖L x‖ := by
  obtain ⟨B,e⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let A := LinearMap.toContinuousLinearMap B
  refine ⟨‖A‖,norm_nonneg _,fun x => ?_⟩
  have eq : A (L x) = x := LinearMap.congr_fun e x
  have b := A.le_opNorm (L x)
  rwa [eq] at b

theorem diag_bound (d : J → ℂ) {R : ℝ} (nn : 0 ≤ R) (b : ∀ i, ‖d i‖ ≤ R) (n : ℕ) :
    ‖Matrix.diagonal d ^ n‖ ≤ R ^ n := by
  rw [Matrix.diagonal_pow]
  apply (Matrix.norm_le_iff (pow_nonneg nn _)).mpr
  intro i j
  by_cases eq : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Pi.pow_apply,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (b i) _
  rw [Matrix.diagonal_apply_ne _ eq,norm_zero]
  exact pow_nonneg nn _

theorem positive_power (F : Endo J →ₗ[ℝ] Matrix J J ℂ)
    (mul : ∀ A B, F (A * B) = F A * F B) (Y : Endo J)
    {m : ℕ} (p : 0 < m) : F (Y^m) = F Y ^ m := by
  induction m with
  | zero => exact (lt_irrefl _ p).elim
  | succ m ih =>
    by_cases z : m = 0
    · simp [z]
    rw [pow_succ,pow_succ,mul,ih (Nat.pos_of_ne_zero z)]

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! In the same coordinates, exponential displacements act by the corresponding scalar displacements. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

open scoped Matrix.Norms.Operator

theorem diagonal_exp (F : Endo J →ₗ[ℝ] Matrix J J ℂ)
    (mul : ∀ A B, F (A * B) = F A * F B) (unit : F 1 = 1) {d : J → ℂ}
    (diag : F Y = Matrix.diagonal d) :
    F (exp Y - 1) = Matrix.diagonal (fun i => exp (d i) - 1) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Endo J)
  let H : Endo J →+* Matrix J J ℂ :=
    { toFun := F
      map_one' := unit
      map_mul' := mul
      map_zero' := map_zero F
      map_add' := map_add F }
  have c := LinearMap.continuous_of_finiteDimensional F
  have e : F (exp Y) = exp (F Y) := NormedSpace.map_exp H c Y
  rw [map_sub,unit,e,diag,Matrix.exp_diagonal,Pi.exp_def]
  exact (congrArg (fun M : Matrix J J ℂ => Matrix.diagonal (fun i => exp (d i)) - M)
    (Matrix.diagonal_one (n:=J) (α:=ℂ)).symm).trans (Matrix.diagonal_sub _ _)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! A diagonal coordinate of an operator is bounded by its operator norm. For normal operators the converse needs neither orthogonality of the change of basis nor an ambient norm comparison constant. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

open scoped Matrix.Norms.Elementwise

theorem row_small (F : Endo J →ₗ[ℝ] Matrix J J ℂ)
    (mul : ∀ A B, F (A * B) = F A * F B) (unit : F 1 = 1) {d : J → ℂ}
    (diag : F Y = Matrix.diagonal d) (i : J) : ‖d i‖ ≤ ‖Y‖ := by
  let f := (Matrix.entryLinearMap ℝ ℂ i i).comp F
  by_contra! gap
  have p : ∀ x, ∃ y, ‖y‖ ≤ ‖Y‖ * ‖x‖ ∧ f y = d i * f x := by
    intro x
    refine ⟨Y*x,norm_mul_le _ _,?_⟩
    change F (Y*x) i i = d i * F x i i
    rw [mul,diag,Matrix.diagonal_mul]
  have e := annihilate (E:=Endo J) f (norm_nonneg _) gap p 1
  change F 1 i i = 0 at e
  rw [unit,Matrix.one_apply_eq] at e
  exact one_ne_zero e

theorem normal_bound (norm : Commute (star Y) Y)
    (F : Endo J →ₗ[ℝ] Matrix J J ℂ) (inj : Function.Injective F)
    (mul : ∀ A B, F (A * B) = F A * F B) {d : J → ℂ} (diag : F Y = Matrix.diagonal d)
    {R : ℝ} (nn : 0 ≤ R) (freq : ∀ i, ‖d i‖ ≤ R) : ‖Y‖ ≤ R := by
  obtain ⟨C,nc,b⟩ := domination F inj
  apply remove_loss (c:=C) nn
  intro n
  have powers := normal_powers (E:=Endo J) (x:=Y)
  have j := powers norm n
  have e := positive_power F mul Y (show 0 < (2:ℕ)^n from by positivity)
  rw [←j]
  refine (b _).trans (mul_le_mul_of_nonneg_left ?_ nc)
  rw [e,diag]
  exact diag_bound d nn freq _

theorem skew_normal (h : Y ∈ Gauge.tangent (⊤ : Subgroup (Turn J))) :
    Commute (star Y) Y := by
  rw [skew_star h]
  exact (Commute.refl Y).neg_left

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The operator-norm chord has a scalar formula up to the half-turn, with the zero-dimensional case included. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem arc_formula (h : Y ∈ Gauge.tangent (⊤ : Subgroup (Turn J))) (b : ‖Y‖ ≤ Real.pi) :
    dist (exp Y) (1:Endo J) = arcChord ‖Y‖ := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Endo J)
  obtain ⟨F,inj,mul,unit,d,diag,pure⟩ := diagonalize h
  have disp := diagonal_exp F mul unit diag
  have en := normal_exp (E:=Endo J) (x:=Y)
  have normal : Commute (star (exp Y-1)) (exp Y-1) :=
    en (skew_star h)
  have le := row_small F mul unit diag
  have eq (i : J) := pure_chord (pure i) ((le i).trans b)
  rw [dist_eq_norm]
  apply le_antisymm
  · apply normal_bound normal F inj mul disp (arc_nonneg (norm_nonneg _) b)
    intro i
    rw [eq]
    exact arc_mono (norm_nonneg _) b (le i)
  by_cases ne : (Finset.univ : Finset J).Nonempty
  · obtain ⟨i,_,m⟩ := Finset.univ.exists_max_image (fun k => ‖d k‖) ne
    have lower := normal_bound (skew_normal h) F inj mul diag (norm_nonneg (d i))
      (fun j => m j (Finset.mem_univ _))
    rw [le_antisymm lower (le i),←eq i]
    exact row_small F mul unit disp i
  have z := normal_bound (skew_normal h) F inj mul diag (le_refl (0:ℝ))
    (fun i => (ne ⟨i,Finset.mem_univ _⟩).elim)
  rw [le_antisymm z (norm_nonneg Y),arcChord,zero_div,Real.sin_zero,mul_zero]
  exact norm_nonneg _

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end
