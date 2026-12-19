import MultiplicativeConvolutions.CodedPolynomialExclusions
import MultiplicativeConvolutions.UniformAnalyticMassLoss
import MultiplicativeConvolutions.LocalDirectionalTaylor
import MultiplicativeConvolutions.LocalTaylorCoefficients

/-! The local analytic mass loss can be attained by whole finite
product cylinders, not by an arbitrary measurable tail event.
This is the form needed for refinements between consecutive stops. -/
noncomputable section
namespace MultiplicativeConvolutions.LocalCylinderLoss
open Set Metric MeasureTheory MeasureTheory.Measure Finset
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CompactTaylorCoefficients
open MultiplicativeConvolutions.MultilinearTaylorPolynomial
open MultiplicativeConvolutions.DirectionalTaylorRemainder
open MultiplicativeConvolutions.DiagonalTaylorRescaling
open MultiplicativeConvolutions.ScaledPolynomialWitness
open MultiplicativeConvolutions.PolynomialPerturbation
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.LocalDirectionalTaylor
open MultiplicativeConvolutions.LocalTaylorCoefficients
open scoped ENNReal

variable {I Z : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace Z] [CompactSpace Z] {m : ℕ}

theorem uniform_local_analytic_cylinder_loss
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (f : Z→(I→ℝ)→ℝ) (x : Z→(I→ℝ)) (M : ℕ) {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω)
    (hA : ∀ z,AnalyticOnNhd ℝ (f z) Ω) (hx : ∀ z,x z∈Ω)
    (hD : ∀ n≤M,Continuous (fun z=>iteratedFDeriv ℝ n (f z) (x z)))
    (hJet : ∀ z,∃ n≤M,iteratedFDeriv ℝ n (f z) (x z)≠0)
    {β B R L η : ℝ} (hη : 0<η) (hβ : 0<β) (hβ1 : β≤1) (hB : 0≤B) (hR : 0≤R) (hL : 0≤L)
    (hCarry : ∀ y,‖jointCode E S y‖≤R)
    (hNext : ∀ z (w : I→ℝ),‖w‖≤η → ∀ t∈Set.Icc (0:ℝ) 1,
        x z+t • w∈Ω ∧ ‖iteratedFDeriv ℝ (M+1) (f z) (x z+t • w)‖≤L) :
    ∃ n : ℕ,∃ ε k : ℝ,0<ε ∧ 0<k ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ (q : ℝ),0<q → q<ε → ∀ z (v : I→ℝ), (∀ i,β≤|v i| ∧ |v i|≤B) →
      ∃ G : Finset (I→Fin n→Fin m),
        p≤(Measure.pi (fun i=>law (μ i))) (⋃ j∈G,jointCell j) ∧
        ∀ w∈G,∀ y∈jointCell w,k*q^M < |f z (x z+fun i=>q*v i*(jointCode E S y i))| := by
  obtain ⟨a,ha,hNorm⟩ := local_nonvanishing_taylorCoefficients f x M (fun z=>hA z _ (hx z)) hD hJet
  let d : Exponent I M→I→₀ℕ := exponents M
  obtain ⟨n,t,ht,p,hp,H⟩ := uniform_fixed_depth_polynomial_exclusions E S μ hμ d (exponents_injective M)
  let C := L*(B*R)^(M+1)/(M.factorial:ℝ)
  let A := β^M*a
  let ε := min (min 1 (η/(B*R+1))) (t*A/(2*(C+1)))
  have hC : 0≤C := by dsimp [C]; positivity
  have hA0 : 0<A := by dsimp [A]; positivity
  have hε : 0<ε := lt_min (lt_min one_pos (by positivity)) (by positivity)
  refine ⟨n,ε,t*A/2,hε,by positivity,p,hp,fun q hq hqε z v hv=>?_⟩
  have hq1 : q≤1 := hqε.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  let c := taylorCoefficients (f z) M (x z)
  let c' (j : Exponent I M) := (q^(degree (d j))*multiplier (d j) v)*c j
  have hScale : A*q^M≤‖c'‖ := by
    have hBnd := norm_scaled_coefficients (degree ∘ d) c (fun j=>multiplier (d j) v)
      hq hq1 (pow_pos hβ M) (fun j=>j.2)
      (fun j=>multiplier_abs_lower (d j) v hβ hβ1 (fun i=>(hv i).1) j.2)
    calc
      _ = β^M*q^M*a := by dsimp [A]; ring
      _ ≤ β^M*q^M*‖c‖ := mul_le_mul_of_nonneg_left (hNorm z) (by positivity)
      _ ≤ _ := hBnd
  have hc' : 0<‖c'‖ := (by positivity : 0<A*q^M).trans_le hScale
  let unit : Exponent I M→ℝ := ‖c'‖⁻¹ • c'
  have hu : ‖unit‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc'),inv_mul_cancel₀ hc'.ne']
  obtain ⟨G,hG,hBig⟩ := H unit hu
  refine ⟨G,hG,fun w hw y hy=>?_⟩
  let u := jointCode E S y
  let vq (i : I) := q*v i*u i
  have hV : ‖vq‖≤q*(B*R) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hUi : |u i|≤R := (norm_le_pi_norm u i).trans (hCarry y)
    calc
      ‖vq i‖=q*(|v i| * |u i|) := by simp [vq,Real.norm_eq_abs,abs_of_pos hq,mul_assoc]
      _ ≤ q*(B*R) := mul_le_mul_of_nonneg_left (mul_le_mul (hv i).2 hUi (abs_nonneg _) hB) hq.le
  have hV1 : ‖vq‖≤η := by
    have Hq : q*(B*R+1)≤η := (le_div_iff₀ (by positivity)).mp
      (hqε.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    exact hV.trans (by linarith only [Hq,hq])
  have hF : ContDiffOn ℝ (M+1:ℕ) (f z) Ω := (hA z).contDiffOn hΩ.uniqueDiffOn
  have approx : |f z (x z+vq)-MvPolynomial.eval u (poly d c')|≤C*q^(M+1) := by
    have HE : MvPolynomial.eval u (poly d c')=taylorDiagonal (f z) M (x z) vq := by
      rw [←eval_diagonal_rescale,show poly d c=taylorPoly (f z) M (x z) from poly_taylorCoefficients _ _ _,
        eval_taylorPoly]
    rw [HE,←Real.norm_eq_abs]
    refine (directional_taylor_remainder_on (f z) (x z) vq hΩ hF (fun t ht=>(hNext z vq hV1 t ht).1) (fun t ht=>(hNext z vq hV1 t ht).2)).trans ?_
    calc
      _ ≤ L*(q*(B*R))^(M+1)/(M.factorial:ℝ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV _) hL) (by positivity)
      _ = C*q^(M+1) := by rw [mul_pow]; dsimp [C]; ring
  have hS : t*‖c'‖ < |MvPolynomial.eval u (poly d c')| := by
    have Hc : t < |MvPolynomial.eval u (poly d unit)| := hBig w hw y hy
    rw [show MvPolynomial.eval u (poly d unit)=‖c'‖⁻¹*MvPolynomial.eval u (poly d c') from eval_poly_scale _ _ _ _,
      abs_mul,abs_of_pos (inv_pos.mpr hc'),←div_eq_inv_mul] at Hc
    exact (lt_div_iff₀ hc').mp Hc
  have hError : C*q^(M+1)≤t*A/2*q^M := by
    have Hq : q*(2*(C+1))<t*A := (lt_div_iff₀ (by positivity)).mp (hqε.trans_le (min_le_right _ _))
    have Hc : C*q≤t*A/2 := by nlinarith only [Hq,hq]
    rw [pow_succ,show C*(q^M*q)=(C*q)*q^M by ring]
    exact mul_le_mul_of_nonneg_right Hc (by positivity)
  have hT : t*(A*q^M)≤t*‖c'‖ := mul_le_mul_of_nonneg_left hScale ht.le
  have hTriangle : |MvPolynomial.eval u (poly d c')|≤|f z (x z+vq)|+|f z (x z+vq)-MvPolynomial.eval u (poly d c')| := by
    have e : MvPolynomial.eval u (poly d c')=f z (x z+vq)+(-(f z (x z+vq)-MvPolynomial.eval u (poly d c'))) := by ring
    conv_lhs => rw [e]
    simpa only [abs_neg] using abs_add_le (f z (x z+vq)) (-(f z (x z+vq)-MvPolynomial.eval u (poly d c')))
  change t*A/2*q^M < |f z (x z+vq)|
  nlinarith only [hS,hT,hTriangle,approx,hError]


end MultiplicativeConvolutions.LocalCylinderLoss
