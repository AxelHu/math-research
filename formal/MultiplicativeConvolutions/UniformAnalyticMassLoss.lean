import MultiplicativeConvolutions.CompactTaylorCoefficients
import MultiplicativeConvolutions.DiagonalTaylorRescaling

/-! Combine the genuine nonzero analytic jet, finite polynomial
coordinates, signed diagonal rescaling and the Taylor remainder.
This is a uniform one-step positive-mass witness at the actual
rescaled function, before assembling the stopped-prefix filtration. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformAnalyticMassLoss
open Finset Set MeasureTheory
open MultiplicativeConvolutions.CompactTaylorCoefficients
open MultiplicativeConvolutions.MultilinearTaylorPolynomial
open MultiplicativeConvolutions.DirectionalTaylorRemainder
open MultiplicativeConvolutions.DiagonalTaylorRescaling
open scoped ENNReal

variable {I Z : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace Z] [CompactSpace Z]

theorem uniform_local_mass_witness
    (μ : I→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)] (hμ : ∀ i,(μ i).support.Infinite)
    (f : Z→(I→ℝ)→ℝ) (x : Z→(I→ℝ)) (M : ℕ) (hA : ∀ z,AnalyticOn ℝ (f z) Set.univ)
    (hD : ∀ n≤M,Continuous (fun z=>iteratedFDeriv ℝ n (f z) (x z)))
    (hJet : ∀ z,∃ n≤M,iteratedFDeriv ℝ n (f z) (x z)≠0)
    {β B R L : ℝ} (hβ : 0<β) (hβ1 : β≤1) (hB : 0≤B) (hR : 0≤R) (hL : 0≤L)
    (hCarry : ∀ᵐ y ∂Measure.pi μ,‖y‖≤R)
    (hNext : ∀ z (w : I→ℝ),‖w‖≤B*R → ∀ t∈Set.Icc (0:ℝ) 1,
        ‖iteratedFDeriv ℝ (M+1) (f z) (x z+t • w)‖≤L) :
    ∃ ε k : ℝ,0<ε ∧ 0<k ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ (q : ℝ),0<q → q<ε → ∀ z (v : I→ℝ), (∀ i,β≤|v i| ∧ |v i|≤B) →
        p≤(Measure.pi μ) {y | k*q^M < |f z (x z+fun i=>q*v i*y i)|} := by
  obtain ⟨a,ha,hNorm⟩ := nonvanishing_taylorCoefficients f x M hA hD hJet
  let C := L*(B*R)^(M+1)/(M.factorial:ℝ)
  obtain ⟨ε,k,hε,hk,p,hp,H⟩ := witness_from_diagonal_taylor_error μ hμ (exponents (I:=I) M)
    (exponents_injective M) M (fun j=>j.2) ha hβ hβ1 (show 0≤C from by dsimp [C]; positivity)
  refine ⟨min 1 ε,k,lt_min one_pos hε,hk,p,hp,fun q hq hqε z v hv=>?_⟩
  have hq₁ : q≤1 := hqε.le.trans (min_le_left _ _)
  refine H q hq (hqε.trans_le (min_le_right _ _)) (taylorCoefficients (f z) M (x z)) v
    (hNorm z) (fun i=>(hv i).1) (fun y=>f z (x z+fun i=>q*v i*y i)) ?_
  refine hCarry.mono fun y hy=>?_
  let w (i : I) := q*v i*y i
  have hWq : ‖w‖≤q*(B*R) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hyi : |y i|≤R := (norm_le_pi_norm y i).trans hy
    calc
      ‖w i‖=q*(|v i| * |y i|) := by simp [w,Real.norm_eq_abs,abs_of_pos hq,mul_assoc]
      _ ≤ q*(B*R) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hv i).2 hyi (abs_nonneg _) hB) hq.le
  have hW : ‖w‖≤B*R := hWq.trans (mul_le_of_le_one_left (by positivity) hq₁)
  have hf : ContDiff ℝ (M+1:ℕ) (f z) :=
    contDiffOn_univ.mp ((hA z).contDiffOn uniqueDiffOn_univ)
  rw [poly_taylorCoefficients,eval_taylorPoly]
  change ‖f z (x z+w)-taylorDiagonal (f z) M (x z) w‖≤C*q^(M+1)
  refine (directional_taylor_remainder (f z) (x z) w hf (hNext z w hW)).trans ?_
  calc
    _ ≤ L*(q*(B*R))^(M+1)/(M.factorial:ℝ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hWq _) hL) (by positivity)
    _ = C*q^(M+1) := by rw [mul_pow]; dsimp [C]; ring


end MultiplicativeConvolutions.UniformAnalyticMassLoss
