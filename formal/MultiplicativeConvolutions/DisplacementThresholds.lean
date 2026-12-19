import MultiplicativeConvolutions.OneSidedMeanTail

/-! Numerics for the displacement argument: the gain in projected entropy
persists outside a small event, and the stationary path lower bound
eventually contradicts the resulting strict deficit. -/
noncomputable section
namespace MultiplicativeConvolutions.DisplacementThresholds
open MeasureTheory Set Filter
open MultiplicativeConvolutions.OneSidedMeanTail
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω]

theorem displacement_upper_log_tail (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Ω→ℝ) (hF : Measurable F) (hI : Integrable F Q) (hPos : ∀ x,0≤F x)
    (G : Set Ω) (hG : MeasurableSet G)
    (D γ ρ b a c ε : ℝ) (hD : 0≤D) (hγ : 0≤γ) (hρ : 0<ρ) (hb : 0<b)
    (ha : 0≤a) (hc : 0≤c) (hε : 0≤ε) (hL : 0≤(D-γ)*b-a)
    (hLow : ∀ x∈G,(D-γ)*b-a≤F x) (hMean : (∫ x,F x ∂Q)≤D*b+c)
    (hExc : Q.real Gᶜ≤ε) :
    Q.real {x | (D+ρ/4)*b≤F x} ≤ ε+ (4/ρ)*(γ+(a+c)/b+D*ε) := by
  let L := (D-γ)*b-a
  let U := (D+ρ/4)*b
  let A := D*b+c-L*Q.real G
  have hU : L<U := by unfold L U; nlinarith only [mul_pos hρ hb,mul_nonneg hγ hb.le,ha]
  have hUb : ρ*b/4≤U-L := by unfold U L; nlinarith only [mul_nonneg hγ hb.le,ha]
  have hPosB : 0<ρ*b/4 := by positivity
  have hMain := upper_tail_with_lower_floor Q F hF hI hPos G hG L U (D*b+c) hL hU hLow hMean
  change Q.real {x | U≤F x}≤Q.real Gᶜ+A/(U-L) at hMain
  have hA : A≤γ*b+a+c+D*b*ε := by
    have hE : Q.real Gᶜ=1-Q.real G := by rw [measureReal_compl hG,probReal_univ]
    have hL' : L≤D*b := by unfold L; nlinarith only [mul_nonneg hγ hb.le,ha]
    have hD' : A = γ*b+a+c+L*Q.real Gᶜ := by unfold A L; rw [hE]; ring
    rw [hD']
    have h0 : L*Q.real Gᶜ≤L*ε := mul_le_mul_of_nonneg_left hExc hL
    have h1 : L*ε≤(D*b)*ε := mul_le_mul_of_nonneg_right hL' hε
    linarith only [h0,h1]
  have hNonneg : 0≤γ*b+a+c+D*b*ε := by positivity
  have hRat : (γ*b+a+c+D*b*ε)/(ρ*b/4)=(4/ρ)*(γ+(a+c)/b+D*ε) := by
    field_simp [hρ.ne',hb.ne']; ring
  exact hMain.trans (add_le_add hExc
    (((div_le_div_of_nonneg_right hA (sub_nonneg.mpr hU.le)).trans
      (div_le_div_of_nonneg_left hNonneg hPosB hUb)).trans_eq hRat))

theorem no_large_displacement_from_deficit
    (ρ B loss ε : ℝ) (hρ : 0<ρ) (_hρ₁ : ρ≤1) (hB : 0<B) (hLoss : 0≤loss)
    (hLoss' : loss≤(ρ/8)*B) (hε : 0≤ε) (hε' : ε≤ρ/8)
    (H : ℝ) (hLow : (1-ε)*(B-loss)≤H) (hHigh : H≤(1-ρ/2)*B) : False := by
  have hl : ε*loss≥0 := mul_nonneg hε hLoss
  have hE : ε*B≤(ρ/8)*B := mul_le_mul_of_nonneg_right hε' hB.le
  have hP : 0<ρ*B := mul_pos hρ hB
  nlinarith only [hLoss',hE,hl,hP,hLow,hHigh]

end MultiplicativeConvolutions.DisplacementThresholds
