import MultiplicativeConvolutions.OriginalTaggedReportMean

/-! Disclosing the stopped-word probability class costs o(n) uniformly
over all physical starts and calendars, including empty arms. -/
noncomputable section
namespace MultiplicativeConvolutions.DisclosureBudget
open Set
open MultiplicativeConvolutions.StoppedWeightDisclosure
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualRenewalState
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {m : I→ℕ} {V : I→Type*} [∀ i,Fintype (V i)]
def typeBudget (V : I→Type*) [∀ i,Fintype (V i)] (m : I→ℕ) (δ n : ℝ) : ℝ :=
  (Fintype.card (WeightLetter V m):ℝ)*Real.log ((Fintype.card I:ℝ)*(n/δ+1)+1)

theorem physical_type_cost (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)
    (n : ℝ) (hn : 0≤n) (z : State I×Flat V) (hz : ∀ i,0≤(z.1 i).1) :
    let k := calCut e hδ hE n (fun i=>(z.1 i).1) z.2
    Real.log (Fintype.card (CountCode V m k))≤typeBudget V m δ n := by
  intro k
  have hk (i : I) : (k i:ℝ)≤n/δ+1 := (show (k i:ℝ)≤(cutCap δ n:ℝ) by
    exact_mod_cast calCut_le_cap e hδ hE n z.1 z.2 hz i).trans (Nat.ceil_lt_add_one (div_nonneg hn hδ.le)).le
  have hS := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hk i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hS
  simp only [typeBudget,CountCode,Fintype.card_fun,Fintype.card_sigma,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_sum,Real.log_pow]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)

theorem disclosure_sublinear (δ : ℝ) (hδ : 0<δ) (ε : ℝ) (hε : 0<ε) :
    ∃ c : ℝ,∀ n≥0,typeBudget V m δ n≤ε*n+c := by
  let A := (Fintype.card I:ℝ)
  let L := (Fintype.card (WeightLetter V m):ℝ)
  let b := A+1
  let a := A/δ
  have ha : 0≤a := div_nonneg (Nat.cast_nonneg _) hδ.le
  have hL : 0≤L := Nat.cast_nonneg _
  have hb : 0<b := by dsimp [b,A];positivity
  let r := ε/(L*a+1)
  have hr : 0<r := div_pos hε (by nlinarith only [mul_nonneg hL ha])
  have hSlope : L*r*a≤ε := by
    calc
      _ = r*(L*a) := by ring
      _ ≤ r*(L*a+1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = ε := div_mul_cancel₀ _ (by nlinarith only [mul_nonneg hL ha])
  refine ⟨L*(r*b-1-Real.log r),fun n hn=>?_⟩
  have hX : 0<a*n+b := add_pos_of_nonneg_of_pos (mul_nonneg ha hn) hb
  have h := Real.log_le_sub_one_of_pos (mul_pos hr hX)
  rw [Real.log_mul hr.ne' hX.ne'] at h
  change L*Real.log (A*(n/δ+1)+1)≤_
  rw [show A*(n/δ+1)+1=a*n+b by dsimp [a,b];ring]
  have hh := mul_le_mul_of_nonneg_left h hL
  nlinarith only [hh,mul_le_mul_of_nonneg_right hSlope hn]

end MultiplicativeConvolutions.DisclosureBudget
