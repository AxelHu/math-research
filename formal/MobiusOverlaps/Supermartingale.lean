import MobiusOverlaps.Trials

/-! The no-success potential is a supermartingale on prefix
cylinders. No independence between trials is needed. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace MobiusOverlaps.Cuts.Process

variable {A : Type*} [MeasurableSpace A] (p : Process A)
  {a : ℕ} {κ : ℝ} (f : Target A a)

theorem after_bad (j : ℕ) {x : Path A} (h : ¬p.available a κ j x) :
    p.capital κ f (j+1) x = p.capital κ f j x := by
  simp [capital,p.missed_succ,hit,h,score]

theorem after_good (j : ℕ) {x : Path A} (h : p.available a κ j x) :
    p.capital κ f (j+1) x = if block (a*j) a x = f j (block 0 (a*j) x) then 0
      else p.capital κ f j x * (1-κ)⁻¹ := by
  by_cases e : block (a*j) a x = f j (block 0 (a*j) x)
  · simp [capital,p.missed_succ,hit,h,e]
  · by_cases m : p.missed κ f j x <;>
      simp [capital,p.missed_succ,hit,h,e,m,score,pow_succ]

variable [MeasurableSingletonClass A] [Nonempty A]

omit [Nonempty A] in
theorem miss_bound (j : ℕ) {u : Word A (a*j)} (g : p.good a κ u) :
    p.law.real (cylinder 0 u ∩ (cylinder (a*j) (f j u))ᶜ) ≤
      p.law.real (cylinder 0 u) * (1-κ) := by
  rw [←Set.diff_eq]
  have e := measureReal_diff_add_inter (μ := p.law) (s := cylinder 0 u)
    (cylinder_measurable (a*j) (f j u))
  linarith only [e,g (f j u)]

theorem cylinder_step (hk : κ < 1) (j : ℕ) (u : Word A (a*j)) :
    (∫ x in cylinder 0 u, p.capital κ f (j+1) x ∂p.law) ≤
      ∫ x in cylinder 0 u, p.capital κ f j x ∂p.law := by
  let z := p.capital κ f j (extend u)
  have zpos : 0 ≤ z := p.capital_nonneg κ f hk _ _
  have prev : EqOn (p.capital κ f j) (fun _ => z) (cylinder 0 u) :=
    fun _ hx => (p.capital_depends κ f j).value hx
  have S := cylinder_measurable 0 u
  by_cases g : p.good a κ u
  · let T := cylinder (a*j) (f j u)
    have ht : MeasurableSet T := cylinder_measurable _ _
    have upcoming : EqOn (p.capital κ f (j+1)) (Tᶜ.indicator (fun _ => z * (1-κ)⁻¹))
        (cylinder 0 u) := by
      intro x hx
      have e : block 0 (a*j) x = u := hx
      have y : p.available a κ j x := by rw [available,e]; exact g
      rw [p.after_good f j y,e,prev hx]
      by_cases h : block (a*j) a x = f j u
      · rw [if_pos h,indicator_of_notMem (show x ∉ Tᶜ from not_not.mpr h)]
      · rw [if_neg h,indicator_of_mem (show x ∈ Tᶜ from h)]
    rw [setIntegral_congr_fun S upcoming,setIntegral_congr_fun S prev,
      setIntegral_indicator ht.compl,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
    have h := sub_pos.mpr hk
    refine (mul_le_mul_of_nonneg_right (p.miss_bound f j g) (mul_nonneg zpos (by positivity))).trans_eq ?_
    field_simp
  · refine le_of_eq (setIntegral_congr_fun S ?_)
    intro x hx
    apply p.after_bad f
    have e : block 0 (a*j) x = u := hx
    rw [available,e]
    exact g

variable [Fintype A]

theorem unconditioned (hk : κ < 1) (t : ℕ) :
    (∫ x, p.capital κ f t x ∂p.law) ≤ 1 := by
  induction t with
  | zero =>
    simp [capital,missed,score]
  | succ t ih =>
    refine le_trans ?_ ih
    rw [integrate_prefix (a*t) ((p.capital_depends κ f (t+1)).integrable p.law),
        integrate_prefix (a*t) ((p.capital_depends κ f t).integrable p.law)]
    exact Finset.sum_le_sum fun u _ => p.cylinder_step f hk t u

end MobiusOverlaps.Cuts.Process
