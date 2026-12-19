import MultiplicativeConvolutions.UniversalWordPairs
import Mathlib.Analysis.SpecialFunctions.Exp
/-! The word-budget exceptional error divided by depth tends to zero. -/
noncomputable section
namespace MultiplicativeConvolutions.WordTailError
open Filter Topology
open scoped Classical
open MultiplicativeConvolutions.UniversalWordPairs
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.CalendarInformationBounds
variable {I : Type*} [Fintype I] (m : I→ℕ)

theorem wordBudget_linear (δ : ℝ) (hδ : 0<δ) :
    ∃ c : ℝ,0≤c ∧ ∀ n : ℕ,1≤n → 0≤wordBudget m δ n ∧ wordBudget m δ n≤c*n := by
  let D := Real.log (Fintype.card (Letters m))
  have hD : 0≤D := Real.log_natCast_nonneg _
  refine ⟨(1/δ+1)*D,by positivity,fun n hn=>?_⟩
  let K := cutCap δ n
  let e : Prefix (fun _ : I=>K) (fun i=>Option (Fin (m i))) ≃ (Fin K→Letters m) :=
    ⟨fun w j i=>w ⟨i,j⟩,fun a p=>a p.2 p.1,fun _=>rfl,fun _=>rfl⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_fun,Fintype.card_fin] at he
  have hr : wordBudget m δ n=(K:ℝ)*D := by
    unfold wordBudget
    rw [he,Nat.cast_pow,Real.log_pow]
  have hk : (K:ℝ)≤(1/δ+1)*n := by
    have h := (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hδ.le)).le
    have h₁ : (1:ℝ)≤n := by exact_mod_cast hn
    change (⌈(n:ℝ)/δ⌉₊:ℝ)≤_
    linarith only [h,h₁,show (1/δ+1)*(n:ℝ)=n/δ+n by ring]
  rw [hr]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hD,(mul_le_mul_of_nonneg_right hk hD).trans_eq (by ring)⟩

theorem wordTail_negligible (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n : ℕ=>wordBudget m δ n*Real.exp (-(n:ℝ))/(n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,_,hc⟩ := wordBudget_linear m δ hδ
  have he : Tendsto (fun n : ℕ=>c*Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul c
  apply squeeze_zero' _ _ he
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (mul_nonneg (hc n hn).1 (Real.exp_pos _).le) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n from hn)
    apply (div_le_iff₀ hp).mpr
    exact (mul_le_mul_of_nonneg_right (hc n hn).2 (Real.exp_pos _).le).trans_eq (by ring)

end MultiplicativeConvolutions.WordTailError
