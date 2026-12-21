import CutOverlaps.PastEnvelope

/-! A quantitative uniform transfer of lower information tails
on any family of finite future observations. Only the one-copy
marginal law appears on the input side. In particular the bound
is uniform in the label, which can inspect past and future. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells Filter
variable {A K ι : Type*} [MeasurableSpace A] [Countable A]
    (p : Process A)

theorem marginal_transfer (K : Type*) [Fintype K] {η : ℝ} (pos : 0 < η) :
    ∃ b D : ℝ, 0 < b ∧ 1 ≤ D ∧
      ∀ (C : ι → Cells (Path A)) (v : ι → ℝ) (a : ℝ), 0 ≤ a → (∀ u, v u ≤ a) →
      (∀ u, futureOnly (C u)) →
      (∀ u, p.law.real (caught (C u) (stale p.law (v u))) ≤ b) →
      ∀ L : Path A → K → Fin 7, Measurable L → ∃ e : Path A → ℝ,
        Integrable e p.law ∧ (∀ x, 0 ≤ e x) ∧
        (∫ x, e x ∂p.law) ≤ |bits D| + 4*a*η ∧ ∀ u, ∀ᵐ x ∂p.law,
        v u ≤ entropyAt (complete L) p.law (C u) x + e x := by
  obtain ⟨b,hb,common⟩ := common_budget (ι := ι) p K pos
  let M := (Fintype.card (K → Fin 7):ℝ)
  let D := max 1 (M/b)
  have d : 1 ≤ D := le_max_left _ _
  have z := zero_lt_one.trans_le d
  refine ⟨b,D,hb,d,?_⟩
  intro C v a nn le future small L hL
  let T (u) := alarm (complete L) p.law (C u) D
  have pre (u) (x) : p.law.real {y | splice 0 (x,y) ∈ caught (C u) (T u)} ≤ b := by
    apply le_of_mul_le_mul_left _ z
    apply (fixed_past p (C u) L (future u) z x).trans
    exact (div_le_iff₀ hb).mp (le_max_right 1 (M/b))
  obtain ⟨B,mB,hB,safe⟩ := common L hL C T (fun u => alarm_known _ _ _ _) pre
  have fresh (u) (x) :
      p.law.real {y | splice 0 (x,y) ∈ caught (C u) (stale p.law (v u))} ≤ b := by
    apply le_trans _ (small u)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro y hy
    change bits (p.law.real ((C u).atPoint (splice 0 (x,y)))) < v u at hy
    rw [future u] at hy
    exact hy
  obtain ⟨V,mV,hV,recent⟩ := common L hL C (fun u => stale p.law (v u))
    (fun _ => stale_known (complete L) _ _) fresh
  let E := B ∪ V
  have m : MeasurableSet E := mB.union mV
  let r := |bits D| + a*(η+η)
  have rn : 0 ≤ r := by unfold r; positivity
  let e (x : Path A) := r + E.indicator (fun _ => a) x
  have it : Integrable (E.indicator (fun _ => a)) p.law := (integrable_const _).indicator m
  refine ⟨e,(integrable_const r).add it,fun x => add_nonneg rn ?_,?_,fun u => ?_⟩
  · by_cases h : x ∈ E
    · rwa [Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem h]
  · unfold e
    rw [integral_add (integrable_const _) it,integral_const,probReal_univ,one_smul,
      integral_indicator m,setIntegral_const,smul_eq_mul]
    have hE : p.law.real E ≤ η+η := (measureReal_union_le B V).trans (add_le_add hB hV)
    unfold r
    linarith only [mul_le_mul_of_nonneg_right hE nn]
  filter_upwards [safe u,recent u,recover p.law (C u) (complete_sub hL) z nn (le u),
    entropyAt_nonneg p.law (C u) (complete_sub hL)] with x hx hy hz hn
  unfold e
  by_cases h : x ∈ E
  · rw [Set.indicator_of_mem h]
    exact (le u).trans (le_add_of_nonneg_of_le hn (le_add_of_nonneg_left rn))
  rw [Set.indicator_of_notMem h,add_zero]
  have budget := add_le_add (hx (fun t => h (.inl t))) (hy (fun t => h (.inr t)))
  unfold r
  linarith only [hz,mul_le_mul_of_nonneg_left budget nn]

end CutOverlaps.Dictionary.Past
