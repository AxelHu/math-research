import ThreeIndicators.HigherBound

/-!
A finite mixture of supporting priority assignments bounds the objective
on arbitrary finite measure spaces. This is the sufficiency direction of
the matching test once its finite support inequalities have been checked.
-/

noncomputable section
namespace SeparatedIndicators
open Finset MeasureTheory ThreeIndicators.Priority

variable {ι α Ω : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {p q P : ℝ}
variable {w h : ι → ℝ} {T : ι → Set Ω}

def support (p : ℝ) (h v : ι → ℝ) (σ : Equiv.Perm ι) (S : Finset ι) :=
  ∑ i, if i ∈ S ∧ S ⊆ remaining σ i then v i * (h i)^p⁻¹ else 0

def linear (μ : Measure Ω) (p : ℝ) (h v : ι → ℝ) (σ : Equiv.Perm ι) (T : ι → Set Ω) :=
  ∑ i, v i * amount μ p h T (i,remaining σ i)

theorem linear_holder (hpq : p.HolderConjugate q) (hh : ∀ i, 0 < h i)
    (hT : ∀ i, MeasurableSet (T i)) (σ : Equiv.Perm ι) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hc : ∑ i, (v i)^p ≤ P) :
    linear μ p h v σ T ≤ P^p⁻¹ * (sSup (costs μ q h T))^q⁻¹ := by
  let b := fun i => amount μ p h T (i,remaining σ i)
  have hb (i) : 0 ≤ b i :=
    mul_nonneg (Real.rpow_nonneg (hh i).le _) measureReal_nonneg
  have hl := Real.inner_le_Lp_mul_Lq univ v b hpq
  simp only [one_div,abs_of_nonneg (hv _),abs_of_nonneg (hb _)] at hl
  have hd : ∑ i, (b i)^q ≤ sSup (costs μ q h T) := by
    unfold b
    rw [spend_eq μ T σ hpq hh]
    exact le_csSup (costs_bounded μ T hh hpq.symm.pos) (chosen_cost μ q h hT σ)
  have hn : 0 ≤ ∑ i, (v i)^p :=
    sum_nonneg fun i _ => Real.rpow_nonneg (hv i) _
  have hn' : 0 ≤ ∑ i, (b i)^q :=
    sum_nonneg fun i _ => Real.rpow_nonneg (hb i) _
  exact hl.trans (mul_le_mul (Real.rpow_le_rpow hn hc hpq.inv_nonneg)
    (Real.rpow_le_rpow hn' hd hpq.symm.inv_nonneg) (Real.rpow_nonneg hn' _)
    (Real.rpow_nonneg (hn.trans hc) _))

theorem support_integral (hT : ∀ i, MeasurableSet (T i)) (p : ℝ)
    (v h : ι → ℝ) (σ : Equiv.Perm ι) :
    Integrable (fun ω => support p h v σ (active T ω)) μ ∧
    (∫ ω, support p h v σ (active T ω) ∂μ) = linear μ p h v σ T := by
  let L := fun i => (chosen T σ i).indicator (fun _ => v i * (h i)^p⁻¹)
  have hL (i) : Integrable (L i) μ :=
    (integrable_const _).indicator (available_measurable hT _)
  have he : (fun ω => support p h v σ (active T ω)) = (fun ω => ∑ i, L i ω) := by
    funext ω
    apply sum_congr rfl
    intro i _
    by_cases hs : i ∈ active T ω ∧ active T ω ⊆ remaining σ i <;>
      simp [L,chosen,available,hs]
  rw [he]
  refine ⟨integrable_finset_sum _ (fun i _ => hL i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hL i)]
  apply sum_congr rfl
  intro i _
  unfold L chosen
  rw [integral_indicator_const _ (available_measurable hT _),smul_eq_mul,amount]
  ring

theorem support_bound (hpq : p.HolderConjugate q) (hw : ∀ i, 0 < w i)
    (hh : ∀ i, 0 < h i) (hT : ∀ i, MeasurableSet (T i)) (hd : 0 < sSup (costs μ q h T))
    (hP : 0 ≤ P) (σ : α → Equiv.Perm ι) {v : α → ι → ℝ} {π : α → ℝ}
    (hπ : ∀ a, 0 ≤ π a) (hp : ∑ a, π a = 1) (hv : ∀ a i, 0 ≤ v a i)
    (hc : ∀ a, ∑ i, (v a i)^p ≤ P)
    (hs : ∀ S, (weight w h S)^p⁻¹ ≤ ∑ a, π a * support p h (v a) (σ a) S) :
    (objective μ p q w h T / sSup (costs μ q h T))^((q-1)⁻¹) ≤ P := by
  have hi (a) := support_integral (μ := μ) hT p (v a) h (σ a)
  let L := fun a ω => π a * support p h (v a) (σ a) (active T ω)
  have hL (a) : Integrable (L a) μ := (hi a).1.const_mul _
  have hm : mixedRoot μ p w h T ≤ P^p⁻¹ * (sSup (costs μ q h T))^q⁻¹ := by
    have hj : Integrable (fun ω => ∑ a, L a ω) μ := integrable_finset_sum _ fun a _ => hL a
    unfold mixedRoot
    refine le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (weight_nonneg hw hh _) _)
      hj (Filter.Eventually.of_forall fun ω => hs (active T ω))) ?_
    rw [integral_finset_sum _ (fun a _ => hL a)]
    calc
      _ ≤ ∑ a, π a*(P^p⁻¹ * (sSup (costs μ q h T))^q⁻¹) := by
        apply sum_le_sum
        intro a _
        unfold L
        rw [integral_const_mul,(hi a).2]
        exact mul_le_mul_of_nonneg_left (linear_holder hpq hh hT (σ a) (hv a) (hc a)) (hπ a)
      _ = _ := by rw [← sum_mul,hp,one_mul]
  have hn := mixedRoot_nonneg μ p T hw hh
  rw [objective_eq,ratio_power hpq hn hd]
  have ht := (div_le_iff₀ (Real.rpow_pos_of_pos hd q⁻¹)).mpr hm
  have hu := Real.rpow_le_rpow (div_nonneg hn (Real.rpow_nonneg hd.le _)) ht hpq.nonneg
  rwa [Real.rpow_inv_rpow hP hpq.ne_zero] at hu

end SeparatedIndicators
