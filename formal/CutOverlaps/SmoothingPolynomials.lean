import CutOverlaps.PassageFrequencies

/-! A family of polynomial densities on a compact matrix subgroup. Values are defined on the entire ambient orthogonal group so conjugation by the larger group is meaningful. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

def entry (U : Turn K) (i : K × K) : ℝ :=
  U (EuclideanSpace.basisFun K ℝ i.2) i.1

def Balls (G : Subgroup (Turn K)) [MeasurableSpace G] (μ : Measure G) (D : ℕ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ r ∈ Set.Ioc (0:ℝ) 1,
    c*r^D ≤ μ.real (Metric.ball 1 r) ∧ μ.real (Metric.ball 1 r) ≤ C*r^D

structure Kernel (G : Subgroup (Turn K)) [MeasurableSpace G] (μ : Measure G) (D s : ℕ) where
  density : ℕ → Turn K → ℝ
  c : ℝ
  C : ℝ
  pos : 0 < c
  big : 1 ≤ C
  nonneg : ∀ {N : ℕ}, 0 < N → ∀ U, 0 ≤ density N U
  continuous : ∀ {N : ℕ}, 0 < N → Continuous (density N)
  conj : ∀ {N : ℕ}, 0 < N → ∀ U V, density N (U*V*U⁻¹) = density N V
  unit : ∀ {N : ℕ}, 0 < N → (∫ g : G, density N g ∂μ) = 1
  near : ∀ {N : ℕ}, 0 < N → ∀ U, Whirl.frobenius U 1 ≤ c/N →
    c*(N:ℝ)^D ≤ density N U
  moment : ∀ {N : ℕ}, 0 < N → (∫ g : G, Whirl.frobenius (g : Turn K) 1 * density N g ∂μ) ≤ C/N
  upper : ∀ {N : ℕ}, 0 < N → ∀ U, density N U ≤ C*(N:ℝ)^D
  lip : ∀ {N : ℕ}, 0 < N → ∀ U V,
    |density N U - density N V| ≤ C*(N:ℝ)^(D+1)*dist U V
  poly : ∀ {N : ℕ}, 0 < N → ∃ p : MvPolynomial (K × K) ℝ,
    p.totalDegree ≤ s*(N-1) ∧ ∀ U, MvPolynomial.eval (entry U) p = density N U

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! Frobenius and operator distances on the full orthogonal group, including dimension zero. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

open Whirl

theorem op_le (X : Endo K) : ‖X‖ ≤ Real.sqrt (Speed.energy X) := by
  let e : OrthonormalBasis K ℝ (Space K) := EuclideanSpace.basisFun K ℝ
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  calc
    ‖X x‖ = ‖X (∑ i, ⟪e i,x⟫ • e i)‖ := by erw [e.sum_repr' x]
    _ ≤ ∑ i, ‖⟪e i,x⟫ • X (e i)‖ := by
      rw [map_sum]
      simp only [map_smul]
      exact norm_sum_le _ _
    _ = ∑ i, ‖X (e i)‖ * ‖⟪e i,x⟫‖ := by simp only [norm_smul,mul_comm]
    _ ≤ _ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖X (e i)‖)
        (fun i => ‖⟪e i,x⟫‖)
      erw [e.sum_sq_norm_inner_right x,Real.sqrt_sq (norm_nonneg _)] at h
      exact h

theorem dist_le (U V : Turn K) : dist U V ≤ frobenius U V := by
  change dist (Rotor.matrix U) (Rotor.matrix V) ≤ _
  rw [dist_eq_norm]
  exact op_le _

theorem left (R U V : Turn K) : frobenius (R*U) (R*V) = frobenius U V := by
  unfold Whirl.frobenius Speed.energy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let x := EuclideanSpace.basisFun K ℝ i
  change ‖R (U x) - R (V x)‖ ^ 2 = ‖U x - V x‖ ^ 2
  rw [← map_sub,R.norm_map]

theorem right (R U V : Turn K) : frobenius (U*R) (V*R) = frobenius U V := by
  let e : OrthonormalBasis K ℝ (Space K) := EuclideanSpace.basisFun K ℝ
  let X := Rotor.matrix U - Rotor.matrix V
  change Real.sqrt (∑ i, ‖X ((e.map R) i)‖ ^ 2) = Real.sqrt (∑ i, ‖X (e i)‖ ^ 2)
  exact congrArg Real.sqrt ((Speed.energy_basis X (e.map R)).trans (Speed.energy_basis X e).symm)

theorem conj (R U V : Turn K) :
    frobenius (R*U*R⁻¹) (R*V*R⁻¹) = frobenius U V := by
  rw [right,left]

theorem inv (U V : Turn K) : frobenius U⁻¹ V⁻¹ = frobenius U V := by
  have eq : frobenius V U = frobenius U V := by
    unfold Whirl.frobenius Speed.energy
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (norm_sub_rev _ _)
  rw [← left U,← right V,mul_inv_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one,eq]

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! Elementary estimates for the normalized geometric sum on the unit circle. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

theorem pow_lip {L : Type*} [NormedField L] {z w : L} (k : ℕ)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z^k - w^k‖ ≤ (k:ℝ) * ‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have zle : ‖z^k‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    calc
      ‖z^k*z - w^k*w‖ = ‖(z^k-w^k)*w + z^k*(z-w)‖ := by ring_nf
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul]
        exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ih)
          (mul_le_of_le_one_left (norm_nonneg _) zle)

def average (N : ℕ) (z : ℂ) := (∑ j ∈ Finset.range N, z^j) / (N:ℂ)

variable {N : ℕ} {z w : ℂ}

theorem average_one (hN : 0 < N) : average N 1 = 1 := by
  simp only [average,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

theorem average_le (hN : 0 < N) (hz : ‖z‖ = 1) : ‖average N z‖ ≤ 1 := by
  rw [average,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow,hz]

theorem average_lip (hN : 0 < N) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖average N z - average N w‖ ≤ (N:ℝ) * ‖z-w‖ := by
  rw [average,average,← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range N, (N:ℝ) * ‖z-w‖ := by
      apply Finset.sum_le_sum
      intro j hj
      refine (pow_lip j hz.le hw.le).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hj).le)
        (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

theorem average_decay (hz : ‖z‖ = 1) (N : ℕ) :
    ‖average N z‖ * ‖z-1‖ ≤ 2/(N:ℝ) := by
  rw [← norm_mul,average,div_mul_eq_mul_div,geom_sum_mul,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
  norm_num [norm_pow,hz]

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! A finite sum of concentric balls controls any integrable function with the stated radial decay. Two extra powers suffice by telescoping. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

open Metric
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {D N : ℕ} {C B : ℝ}

theorem square_series (m : ℕ) :
    ∑ i ∈ Finset.range m, 1 / ((i:ℝ)+1)^2 ≤ 2 := by
  let a := fun i : ℕ => 2 / ((i:ℝ)+1)
  calc
    _ ≤ ∑ i ∈ Finset.range m, (a i-a (i+1)) := by
      apply Finset.sum_le_sum
      intro i _
      unfold a
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ 2 := by
      rw [Finset.sum_range_sub']
      have : a 0 = 2 := by simp [a]
      rw [this]
      exact sub_le_self _ (by unfold a; positivity)

def shell (o : X) (D N : ℕ) (B : ℝ) (i : ℕ) : X → ℝ :=
  (ball o (((i:ℝ)+1)/N)).indicator (fun _ => B / ((i:ℝ)+1)^(D+2))

theorem shell_int (o : X) (D N : ℕ) (B : ℝ) (i : ℕ) : Integrable (shell o D N B i) μ :=
  (integrable_const _).indicator measurableSet_ball

omit [IsFiniteMeasure μ] in
theorem shell_price (o : X) (hN : 0 < N) (pb : 0 < B)
    (upper : ∀ r > (0:ℝ), μ.real (ball o r) ≤ C*r^D) (i : ℕ) :
    (∫ x, shell o D N B i x ∂μ) ≤ (C*B/(N:ℝ)^D) * (1 / ((i:ℝ)+1)^2) := by
  rw [shell,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (upper (((i:ℝ)+1)/N) (by positivity))
    (by positivity : 0 ≤ B / ((i:ℝ)+1)^(D+2))).trans_eq ?_
  rw [div_pow,pow_add]
  field_simp

theorem radial (o : X) (hN : 0 < N) (pc : 0 < C) (pb : 0 < B)
    (upper : ∀ r > (0:ℝ), μ.real (ball o r) ≤ C*r^D)
    (diam : ∀ x, dist x o ≤ 2)
    {f : X → ℝ} (fi : Integrable f μ) (fn : ∀ x, 0 ≤ f x)
    (decay : ∀ x, (1+(N:ℝ)*dist x o)^(D+2)*f x ≤ B) :
    (∫ x, f x ∂μ) ≤ (2*C*B)/(N:ℝ)^D := by
  let L := Finset.range (2*N+1)
  let g := shell o D N B
  have gi : ∀ i ∈ L, Integrable (g i) μ := fun _ _ => shell_int _ _ _ _ _
  have major (x : X) : f x ≤ ∑ i ∈ L, g i x := by
    let j := ⌊(N:ℝ)*dist x o⌋₊
    have lim : j ≤ 2*N := by
      apply Nat.floor_le_of_le
      push_cast
      exact (mul_le_mul_of_nonneg_left (diam x) (by positivity : 0 ≤ (N:ℝ))).trans_eq
        (mul_comm _ _)
    have mem : j ∈ L := Finset.mem_range.mpr (Nat.lt_succ_of_le lim)
    have near : x ∈ ball o (((j:ℝ)+1)/N) := by
      rw [mem_ball,lt_div_iff₀ (by positivity : (0:ℝ) < N),mul_comm]
      exact Nat.lt_floor_add_one _
    have pos (i) (_ : i ∈ L) : 0 ≤ g i x :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    refine le_trans ?_ (Finset.single_le_sum pos mem)
    simp only [g,shell,Set.indicator_of_mem near]
    rw [le_div_iff₀ (by positivity),mul_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (fn x)).trans
      (decay x)
    rw [add_comm]
    exact add_le_add_right (Nat.floor_le (by positivity)) _
  refine (integral_mono fi (integrable_finset_sum L gi) major).trans ?_
  rw [integral_finset_sum L gi]
  refine (Finset.sum_le_sum (fun i _ => shell_price o hN pb upper i)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (square_series _) (by positivity)).trans_eq (by ring)

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! A Fubini comparison for a restricted output ball. An almost-everywhere upper density bound suffices. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

theorem double_count {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : Measure Ω} [IsFiniteMeasure ν] {μ : Measure X} [IsFiniteMeasure μ]
    {F : Ω → X → ℝ} (E : Set Ω) (me : MeasurableSet E)
    (V : Set X) (a : ℝ)
    (i : Integrable (Function.uncurry F) (ν.prod (μ.restrict V)))
    (lo : ∀ᵐ x ∂ν, E.indicator (fun _ => a) x ≤ ∫ y in V, F x y ∂μ)
    (hi : ∀ᵐ y ∂μ, (∫ x, F x y ∂ν) ≤ 2) : ν.real E * a ≤ μ.real V * 2 := by
  have lower := integral_mono_ae ((integrable_const a).indicator me) i.integral_prod_left lo
  have upper := integral_mono_ae i.integral_prod_right (integrable_const (2:ℝ))
    (ae_restrict_of_ae (s := V) hi)
  rw [integral_indicator me,setIntegral_const,smul_eq_mul] at lower
  have top : (∫ y in V, (∫ x, F x y ∂ν) ∂μ) ≤ ∫ _y in V, (2:ℝ) ∂μ := upper
  rw [setIntegral_const,smul_eq_mul] at top
  exact lower.trans ((integral_integral_swap (f := F) i).le.trans top)

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! Scale the displacement by a fixed dimension-dependent factor, so the associated circle point stays in one chart. The same formulas apply in dimension zero. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

def width (K : Type*) [Fintype K] : ℝ := (Fintype.card K:ℝ) + 1

theorem width_big : 1 ≤ width K := le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem width_pos : 0 < width K := zero_lt_one.trans_le width_big

theorem width_cost (U V : Turn K) : Whirl.frobenius U V ≤ width K * dist U V := by
  refine (Whirl.cost U V).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  apply Real.sqrt_le_iff.mpr
  unfold width
  exact ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card K)]⟩

def columns (U : Turn K) : PiLp 2 (fun _ : K => Space K) :=
  WithLp.toLp 2 (fun i => U (EuclideanSpace.basisFun K ℝ i))

theorem columns_dist (U V : Turn K) : dist (columns U) (columns V) = Whirl.frobenius U V := by
  rw [dist_eq_norm,PiLp.norm_eq_of_L2]
  rfl

theorem frobenius_lip (U V : Turn K) :
    |Whirl.frobenius U 1 - Whirl.frobenius V 1| ≤ width K * dist U V := by
  refine le_trans ?_ (width_cost U V)
  rw [← columns_dist,← columns_dist,← columns_dist]
  exact abs_dist_sub_le _ _ _

theorem dist_two (U V : Turn K) : dist U V ≤ 2 := by
  change dist (Rotor.matrix U) (Rotor.matrix V) ≤ _
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans ((add_le_add (Rotor.matrix_norm U)
    (Rotor.matrix_norm V)).trans_eq (by norm_num))

def offset (U : Turn K) := Whirl.frobenius U 1 / (4 * width K)

theorem offset_nonneg (U : Turn K) : 0 ≤ offset U :=
  div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) width_pos.le)

theorem offset_half (U : Turn K) : offset U ≤ 1/2 := by
  have w : 0 < width K := width_pos
  rw [offset,div_le_iff₀ (by positivity)]
  exact (width_cost U 1).trans ((mul_le_mul_of_nonneg_left (dist_two U 1) w.le).trans_eq
    (by ring))

theorem offset_lip (U V : Turn K) : |offset U - offset V| ≤ dist U V := by
  have w : 0 < width K := width_pos
  rw [offset,offset,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*width K),
    div_le_iff₀ (by positivity)]
  refine (frobenius_lip U V).trans ?_
  nlinarith [mul_nonneg w.le (dist_nonneg (x:=U) (y:=V))]

theorem offset_conj (U V : Turn K) : offset (U*V*U⁻¹) = offset V := by
  have e := Glow.conj U V 1
  rw [mul_one,mul_inv_cancel] at e
  rw [offset,e,offset]

theorem frobenius_sq (U : Turn K) :
    Whirl.frobenius U 1 ^ 2 = ∑ i : K, (2 - 2 * entry U (i,i)) := by
  rw [Whirl.frobenius,Real.sq_sqrt (Speed.energy_nn _)]
  apply Finset.sum_congr rfl
  intro i _
  let x := EuclideanSpace.basisFun K ℝ i
  change ‖U x - x‖ ^ 2 = 2 - 2 * U x i
  rw [norm_sub_sq_real,U.norm_map,show ‖x‖ = 1 from OrthonormalBasis.norm_eq_one _ _]
  have e : ⟪U x,x⟫ = U x i := EuclideanSpace.inner_basisFun_real K _ _
  rw [e]
  ring

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! A Frobenius displacement determines a unit complex number whose real part is affine in the trace. The half-angle stays a fixed distance from the end of the chart. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

def height (r : ℝ) : ℝ := Real.sqrt (1-r^2)
def halfTurn (r : ℝ) : ℂ := ⟨height r,r⟩
def phase (U : Turn K) : ℂ := halfTurn (offset U) ^ 2

variable {r t : ℝ}

theorem height_sq (hr : 0 ≤ r) (small : r ≤ 1/2) :
    height r ^ 2 = 1-r^2 := Real.sq_sqrt (by nlinarith)

theorem height_half (hr : 0 ≤ r) (small : r ≤ 1/2) : 1/2 ≤ height r := by
  have nn : 0 ≤ height r := Real.sqrt_nonneg _
  nlinarith [height_sq hr small]

theorem halfTurn_norm (hr : 0 ≤ r) (small : r ≤ 1/2) : ‖halfTurn r‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
  change height r * height r + r*r = 1^2
  nlinarith [height_sq hr small]

theorem phase_norm (U : Turn K) : ‖phase U‖ = 1 := by
  rw [phase,norm_pow,halfTurn_norm (offset_nonneg U) (offset_half U),one_pow]

theorem phase_re (U : Turn K) : (phase U).re = 1-2*offset U ^ 2 := by
  rw [phase,pow_two,Complex.mul_re]
  change height (offset U) * height (offset U) - offset U * offset U = _
  nlinarith [height_sq (offset_nonneg U) (offset_half U)]

theorem phase_dist (U : Turn K) : ‖phase U-1‖ = 2 * offset U := by
  have nn := offset_nonneg U
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * offset U),
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im]
  have sq := Complex.sq_norm (phase U)
  rw [phase_norm,Complex.normSq_apply] at sq
  linarith [phase_re U]

theorem height_lip (hr : 0 ≤ r) (sr : r ≤ 1/2) (ht : 0 ≤ t) (st : t ≤ 1/2) :
    |height r-height t| ≤ |r-t| := by
  calc
    _ ≤ |height r-height t| * (height r + height t) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [height_half hr sr,height_half ht st])
    _ = |(r-t)*(r+t)| := by
      rw [← abs_of_nonneg (show 0 ≤ height r + height t from
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),← abs_mul,
        mul_comm (height r-height t),← sq_sub_sq,
        height_sq hr sr,height_sq ht st,mul_comm (r-t),← sq_sub_sq]
      rw [show 1-r^2-(1-t^2) = -(r^2-t^2) by ring,abs_neg]
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ r+t by positivity)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)

theorem halfTurn_lip (hr : 0 ≤ r) (sr : r ≤ 1/2) (ht : 0 ≤ t) (st : t ≤ 1/2) :
    ‖halfTurn r - halfTurn t‖ ≤ 2*|r-t| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*|r-t|),Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  have sq := pow_le_pow_left₀ (abs_nonneg _) (height_lip hr sr ht st) 2
  rw [sq_abs,sq_abs] at sq
  change (height r-height t)*(height r-height t) + (r-t)*(r-t) ≤ _
  rw [mul_pow,sq_abs]
  nlinarith [sq_nonneg (r-t)]

theorem phase_lip (U V : Turn K) : ‖phase U - phase V‖ ≤ 4 * dist U V := by
  refine (pow_lip 2 (halfTurn_norm (offset_nonneg U) (offset_half U)).le
    (halfTurn_norm (offset_nonneg V) (offset_half V)).le).trans ?_
  have h := halfTurn_lip (offset_nonneg U) (offset_half U) (offset_nonneg V) (offset_half V)
  norm_num
  linarith [offset_lip U V]

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! Degree bounds for polynomials in the ambient matrix entries. The real part of the chosen circle coordinate has degree one. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

open MvPolynomial

def Degree (d : ℕ) (f : Turn K → ℝ) : Prop :=
  ∃ p : MvPolynomial (K × K) ℝ, p.totalDegree ≤ d ∧ ∀ U, eval (entry U) p = f U

namespace Degree

variable {d e : ℕ} {f g : Turn K → ℝ}

theorem mono (h : Degree d f) (bound : d ≤ e) : Degree e f := by
  obtain ⟨p,hp,eq⟩ := h
  exact ⟨p,hp.trans bound,eq⟩

theorem congr (h : Degree d f) (eq : ∀ U, f U = g U) : Degree d g :=
  (funext eq) ▸ h

theorem const (d : ℕ) (c : ℝ) : Degree d (fun _ : Turn K => c) :=
  ⟨C c,by simp,fun _ => eval_C _⟩

theorem entry_one (i : K × K) : Degree 1 (fun U => entry U i) :=
  ⟨X i,(totalDegree_X i).le,fun _ => eval_X _⟩

theorem sub (a : Degree d f) (b : Degree d g) : Degree d (fun U => f U-g U) := by
  obtain ⟨p,hp,h⟩ := a
  obtain ⟨q,hq,k⟩ := b
  exact ⟨p-q,(totalDegree_sub _ _).trans (max_le hp hq),fun U => by rw [map_sub,h,k]⟩

theorem mul (a : Degree d f) (b : Degree e g) : Degree (d+e) (fun U => f U*g U) := by
  obtain ⟨p,hp,h⟩ := a
  obtain ⟨q,hq,k⟩ := b
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),fun U => by rw [map_mul,h,k]⟩

theorem scale (a : Degree d f) (c : ℝ) : Degree d (fun U => c*f U) := by
  simpa only [zero_add] using (const 0 c).mul a

theorem pow (a : Degree d f) (s : ℕ) : Degree (s*d) (fun U => f U ^ s) := by
  obtain ⟨p,hp,h⟩ := a
  exact ⟨p^s,(totalDegree_pow _ _).trans (Nat.mul_le_mul_left s hp),
    fun U => by rw [map_pow,h]⟩

theorem sum {ι : Type*} (L : Finset ι) (a : ι → Turn K → ℝ)
    (h : ∀ i ∈ L, Degree d (a i)) : Degree d (fun U => ∑ i ∈ L, a i U) := by
  unfold Degree at h
  choose! p hp eq using h
  refine ⟨∑ i ∈ L, p i,totalDegree_finsetSum_le hp,?_⟩
  intro U
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => eq i hi U

theorem first : Degree 1 (fun U : Turn K => (phase U).re) := by
  have sq : Degree 1 (fun U : Turn K => Whirl.frobenius U 1 ^ 2) := by
    refine (sum Finset.univ (fun i U => 2 - 2 * entry U (i,i)) ?_).congr
      (fun U => (frobenius_sq U).symm)
    exact fun _ _ => (const 1 2).sub ((entry_one _).scale 2)
  refine ((const 1 1).sub (sq.scale (2/(4*width K)^2))).congr ?_
  intro U
  rw [phase_re,offset,div_pow]
  ring

end Degree

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! An even power of the geometric average. Its decay controls the first moment as well as the total mass. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

open scoped NNReal

def amp (N : ℕ) (U : Turn K) : ℝ := ‖average N (phase U)‖
def raw (s N : ℕ) (U : Turn K) : ℝ := amp N U ^ (2*s)

variable {s N : ℕ}

theorem amp_nonneg (N : ℕ) (U : Turn K) : 0 ≤ amp N U := norm_nonneg _

theorem amp_le (hN : 0 < N) (U : Turn K) : amp N U ≤ 1 := average_le hN (phase_norm U)

theorem raw_nonneg (s N : ℕ) (U : Turn K) : 0 ≤ raw s N U :=
  pow_nonneg (amp_nonneg _ _) _

theorem raw_le (s : ℕ) (hN : 0 < N) (U : Turn K) : raw s N U ≤ 1 :=
  pow_le_one₀ (amp_nonneg _ _) (amp_le hN U)

theorem raw_conj (s N : ℕ) (U V : Turn K) : raw s N (U*V*U⁻¹) = raw s N V := by
  simp only [raw,amp,phase,offset_conj]

theorem raw_lip (s : ℕ) (hN : 0 < N) (U V : Turn K) :
    |raw s N U - raw s N V| ≤ (8*s)*(N:ℝ)*dist U V := by
  have a : |amp N U - amp N V| ≤ (N:ℝ)*(4 * dist U V) :=
    (abs_norm_sub_norm_le _ _).trans ((average_lip hN (phase_norm U) (phase_norm V)).trans
      (mul_le_mul_of_nonneg_left (phase_lip U V) (by positivity)))
  have p := pow_lip (2*s)
    (show ‖amp N U‖ ≤ 1 by rw [Real.norm_of_nonneg (amp_nonneg _ _)]; exact amp_le hN U)
    (show ‖amp N V‖ ≤ 1 by rw [Real.norm_of_nonneg (amp_nonneg _ _)]; exact amp_le hN V)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at p
  refine p.trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans_eq ?_)
  push_cast
  ring

theorem raw_continuous (s : ℕ) (hN : 0 < N) : Continuous (raw s N (K := K)) := by
  let C : ℝ≥0 := ⟨(8*s)*(N:ℝ),by positivity⟩
  apply LipschitzWith.continuous (K := C)
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [Real.dist_eq]
  exact raw_lip _ hN _ _

theorem raw_near (s : ℕ) (hN : 0 < N) (U : Turn K)
    (small : Whirl.frobenius U 1 ≤ (1/8)/N) :
    (1/2:ℝ)^(2*s) ≤ raw s N U := by
  apply pow_le_pow_left₀ (by norm_num)
  have d : ‖phase U - 1‖ ≤ 4*Whirl.frobenius U 1 := by
    have e : phase (1:Turn K) = 1 := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [phase_dist,offset,← columns_dist,dist_self,zero_div,mul_zero]
    have h := phase_lip U 1
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left (dist_le _ _) (by norm_num))
  have cmp := (average_lip hN (phase_norm U) (norm_one : ‖(1:ℂ)‖ = 1)).trans
    (mul_le_mul_of_nonneg_left d (by positivity))
  have near := (abs_norm_sub_norm_le _ _).trans cmp
  rw [average_one hN,norm_one] at near
  rw [le_div_iff₀ (by positivity : (0:ℝ) < N)] at small
  unfold amp
  linarith [(abs_le.mp near).1]

theorem amp_decay (hN : 0 < N) (U : Turn K) :
    (1+(N:ℝ)*Whirl.frobenius U 1)*amp N U ≤ 4*width K + 1 := by
  have w : 0 < width K := width_pos
  have a := average_decay (phase_norm U) N
  rw [phase_dist,offset,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at a
  unfold amp
  have small := amp_le hN U
  unfold amp at small
  linarith

theorem raw_decay (s : ℕ) (hN : 0 < N) (U : Turn K) :
    (1+(N:ℝ)*Whirl.frobenius U 1)^(2*s) * raw s N U ≤ (4*width K + 1)^(2*s) := by
  have b : 0 ≤ Whirl.frobenius U 1 := Real.sqrt_nonneg _
  rw [raw,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (amp_nonneg _ _)) (amp_decay hN U) _

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! Lower mass from a single ball. All volume assumptions are stated in the operator metric. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]
open Metric
variable {G : Subgroup (Turn K)} [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] {s D N : ℕ}

open scoped NNReal

def mass (μ : Measure G) (s N : ℕ) := ∫ x : G, raw s N (x : Turn K) ∂μ

theorem radial_continuous : Continuous (fun U : Turn K => Whirl.frobenius U 1) := by
  let C : ℝ≥0 := ⟨width K,width_pos.le⟩
  apply LipschitzWith.continuous (K := C)
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [Real.dist_eq]
  exact frobenius_lip U V

theorem raw_int (s : ℕ) (hN : 0 < N) :
    Integrable (fun x : G => raw s N (x : Turn K)) μ :=
  ((raw_continuous s hN).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem moment_int (s : ℕ) (hN : 0 < N) :
    Integrable (fun x : G => Whirl.frobenius (x : Turn K) 1 * raw s N (x : Turn K)) μ :=
  ((radial_continuous.mul (raw_continuous s hN)).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [BorelSpace G] [CompactSpace G] in
theorem Balls.extend (b : Balls G μ D) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
      (∀ r ∈ Ioc (0:ℝ) 1, c*r^D ≤ μ.real (ball 1 r)) ∧
      ∀ r > (0:ℝ), μ.real (ball 1 r) ≤ C*r^D := by
  obtain ⟨c,pc,C,pC,h⟩ := b
  refine ⟨c,pc,max C 1,pC.trans_le (le_max_left _ _),fun r hr => (h r hr).1,?_⟩
  intro r hr
  rcases le_total r 1 with small | big
  · exact (h r ⟨hr,small⟩).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
    (one_le_pow₀ big))

theorem mass_lower {b : ℝ} (s : ℕ) (hN : 0 < N)
    (lo : ∀ r ∈ Ioc (0:ℝ) 1, b*r^D ≤ μ.real (ball 1 r)) :
    (b*(1/8/width K)^D*(1/2)^(2*s))/(N:ℝ)^D ≤ mass μ s N := by
  have pw : 0 < width K := width_pos
  let r := (1/8/width K)/(N:ℝ)
  have r1 : r ≤ 1 := by
    have ng : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [show r = (1/8/width K)/(N:ℝ) from rfl,div_le_iff₀ (by positivity),one_mul]
    exact le_trans (div_le_self (by norm_num) width_big) ((by norm_num : (1:ℝ)/8 ≤ 1).trans ng)
  let a : ℝ := (1/2)^(2*s)
  let B := ball (1:G) r
  have major (x : G) : B.indicator (fun _ => a) x ≤ raw s N (x : Turn K) := by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      refine raw_near _ hN _ ((width_cost _ _).trans ?_)
      have small : dist (x : Turn K) 1 ≤ r := (mem_ball.mp hx).le
      refine (mul_le_mul_of_nonneg_left small pw.le).trans_eq ?_
      unfold r
      field_simp
    rw [Set.indicator_of_notMem hx]
    exact raw_nonneg _ _ _
  have h := integral_mono ((integrable_const a).indicator (show MeasurableSet B from
    measurableSet_ball)) (raw_int s hN (μ := μ)) major
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul] at h
  refine le_trans ?_ h
  have e := mul_le_mul_of_nonneg_right (lo r ⟨by unfold r; positivity,r1⟩)
    (show 0 ≤ a by unfold a; positivity)
  refine le_trans (le_of_eq ?_) e
  unfold r a
  rw [div_pow]
  ring

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! The geometric sum times its conjugate is a double sum of Chebyshev polynomials indexed by the difference of the two exponents. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]

open scoped ComplexConjugate

theorem unit_mul {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]

theorem step {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    (z^(k+2)).re = 2*z.re*(z^(k+1)).re - (z^k).re := by
  have e : z^(k+2) + z^k = z^(k+1) * (z + conj z) := by
    rw [mul_add,pow_succ z (k+1),pow_succ z k,mul_assoc _ z (conj z),unit_mul hz,mul_one]
  rw [Complex.add_conj] at e
  have h := congrArg Complex.re e
  rw [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at h
  linarith

theorem Degree.powers (k : ℕ) : Degree k (fun U : Turn K => (phase U ^ k).re) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa using (Degree.const (K := K) 0 1)
  | one => simpa using (Degree.first (K := K))
  | more k prev last =>
    have hi := ((Degree.first (K := K)).scale 2).mul last
    rw [show 1+(k+1) = k+2 by omega] at hi
    exact (hi.sub (prev.mono (by omega))).congr (fun U => (step (phase_norm U) k).symm)

theorem cross_same (z w : ℂ) : (z*conj w).re = (w*conj z).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem Degree.cross_le {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ i) :
    Degree n (fun U : Turn K => (phase U ^ i * conj (phase U ^ j)).re) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ((Degree.powers a).mono (by omega : a ≤ n)).congr ?_
  intro U
  have h : ‖phase U^j‖ = 1 := by rw [norm_pow,phase_norm,one_pow]
  rw [add_comm j,pow_add,mul_assoc,unit_mul h,mul_one]

theorem Degree.cross {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Degree n (fun U : Turn K => (phase U ^ i * conj (phase U ^ j)).re) := by
  rcases le_total j i with h|h
  · exact Degree.cross_le hi h
  exact (Degree.cross_le hj h).congr (fun _ => cross_same _ _)

theorem average_sq (N : ℕ) (z : ℂ) :
    ‖average N z‖^2 = ((N:ℝ)^2)⁻¹ *
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (z^i * conj (z^j)).re := by
  let Z := ∑ i ∈ Finset.range N, z^i
  have e : ‖Z‖^2 = (Z*conj Z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [average,norm_div,Complex.norm_natCast,div_pow,e,div_eq_inv_mul]
  simp only [Z,map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]

theorem Degree.average_sq (N : ℕ) :
    Degree (N-1) (fun U : Turn K => amp N U ^ 2) := by
  have pairs : Degree (N-1) (fun U : Turn K =>
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (phase U^i * conj (phase U^j)).re) := by
    refine sum _ (fun i U => ∑ j ∈ Finset.range N, (phase U^i * conj (phase U^j)).re) ?_
    intro i hi
    refine sum _ (fun j U => (phase U^i * conj (phase U^j)).re) ?_
    intro j hj
    exact cross (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
      (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
  exact (pairs.scale ((N:ℝ)^2)⁻¹).congr (fun U => (Glow.average_sq N (phase U)).symm)

theorem raw_degree (s N : ℕ) : Degree (s*(N-1)) (raw s N (K := K)) :=
  ((Degree.average_sq N).pow s).congr (fun U => (pow_mul (amp N U) 2 s).symm)

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! One annular estimate bounds the mass plus N times the unnormalized first moment. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]
open Metric
variable {G : Subgroup (Turn K)} [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] {s D N : ℕ}

def first (μ : Measure G) (s N : ℕ) :=
  ∫ x : G, Whirl.frobenius (x : Turn K) 1 * raw s N (x : Turn K) ∂μ

omit [CompactSpace G] [BorelSpace G] in
theorem first_nonneg (μ : Measure G) (s N : ℕ) : 0 ≤ first μ s N :=
  integral_nonneg (fun _ => mul_nonneg (Real.sqrt_nonneg _) (raw_nonneg _ _ _))

theorem mass_first {C : ℝ} (hs : D+2 < s) (hN : 0 < N) (pc : 0 < C)
    (hi : ∀ r > (0:ℝ), μ.real (ball 1 r) ≤ C*r^D) :
    mass μ s N + (N:ℝ)*first μ s N ≤ (2*C*(4*width K+1)^(2*s))/(N:ℝ)^D := by
  have pw : 0 < width K := width_pos
  let f := fun x : G => raw s N x.val +
    (N:ℝ)*(Whirl.frobenius x.val 1*raw s N x.val)
  have fi : Integrable f μ := (raw_int s hN).add ((moment_int s hN).const_mul _)
  have fn (x : G) : 0 ≤ f x :=
    add_nonneg (raw_nonneg _ _ _) (mul_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (raw_nonneg _ _ _)))
  have decay (x : G) : (1+(N:ℝ)*dist x 1)^(D+2)*f x ≤ (4*width K+1)^(2*s) := by
    have h : dist x 1 ≤ Whirl.frobenius x.val 1 := dist_le x.val 1
    have a : 1 ≤ 1+(N:ℝ)*Whirl.frobenius x.val 1 :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    rw [show f x = (1+(N:ℝ)*Whirl.frobenius x.val 1)*raw s N x.val by unfold f;ring,
      ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (raw_nonneg _ _ _)) (raw_decay s hN x.val)
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add_right
        (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)) 1) _) (zero_le_one.trans a)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ a (by omega)
  have test := radial 1 hN pc (by positivity : 0 < (4*width K+1)^(2*s)) hi
    (fun x => dist_two x.val 1) fi fn decay
  unfold f at test
  rw [integral_add (raw_int s hN) ((moment_int s hN).const_mul _),integral_const_mul] at test
  exact test

theorem Balls.comparison (b : Balls G μ D) (hs : D+2 < s) :
    ∃ a > (0:ℝ), ∃ A > (0:ℝ), ∀ N : ℕ, 0 < N →
      a/(N:ℝ)^D ≤ mass μ s N ∧ mass μ s N ≤ A/(N:ℝ)^D ∧
      (N:ℝ)*first μ s N ≤ A/(N:ℝ)^D := by
  obtain ⟨c,pc,C,pC,lo,hi⟩ := b.extend
  have pw : 0 < width K := width_pos
  refine ⟨c*(1/8/width K)^D*(1/2)^(2*s),by positivity,2*C*(4*width K+1)^(2*s),
    by positivity,?_⟩
  intro N hN
  have lower := mass_lower s hN lo
  have upper := mass_first hs hN pC hi
  have small : 0 ≤ mass μ s N := le_trans (by positivity) lower
  exact ⟨lower,(le_add_of_nonneg_right
    (mul_nonneg (by positivity) (first_nonneg μ s N))).trans upper,
    (le_add_of_nonneg_left small).trans upper⟩

end Glow
end CutOverlaps.Dictionary.MetricCode
end
