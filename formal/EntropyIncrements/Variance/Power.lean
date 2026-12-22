import EntropyIncrements.Variance.Embedding
import EntropyIncrements.Variance.Conditional

/-!
# Shifted entropy power under a common-law variance bound

Independent pairs may be on unrelated probability spaces. Equality
requires that every positive-weight positive-entropy factor have a
constant remainder, and that their weights sum to one.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

universe u v
variable {G : Type v} [AddCommGroup G] [IsAddTorsionFree G]
    {J : Type*} [Fintype J] {F : J → Factor.{u} G} {j₀ : J} {w : J → ℝ}

private theorem profile_end {a b : ℝ} (P : Profile a) (Q : Profile b)
    (h : ∀ t, P.M t = Q.M t) : a = b := by
  have hd (t : ℝ) : HasDerivAt (fun x => P.F x - Q.F x) (0:ℝ) t := by
    simpa only [h t,sub_self] using (P.derivative t).fun_sub (Q.derivative t)
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv)
  have h₀ : P.F 0 - Q.F 0 = 0-0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall (hc 0)))
      (P.start.sub Q.start)
  have h₁ : P.F 0 - Q.F 0 = a-b :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall (hc 0)))
      (P.finish.sub Q.finish)
  linarith only [h₀,h₁]

theorem Factor.L_eq_H (P : Factor.{u} G) : P.L = P.H ↔ P.terminal := by
  have he := full_iff_contains P.X P.pos P.total P.finite kept
    (disjoint_from_pairs _ (fun B ht => fractional_power P.X P.pos P.total P.finite B
      (fun _ => 1) (fun _ => zero_le_one) ht) kept)
  rw [Factor.L,Factor.H,he]
  constructor
  · exact fun h => h false (by simp [kept])
  · intro h i hi
    cases i
    · exact h
    · exact False.elim (hi (mem_singleton_self _))

omit [IsAddTorsionFree G] in
theorem Factor.nonnegative (P : Factor.{u} G) : 0 ≤ P.L :=
  countable_nonneg P.law.pos P.law.total _

namespace Criterion

theorem realization (h : Criterion F j₀ w) :
    (∀ j, (F j).H = (F j₀).H) ∧
    ∃ A : RealData w (F j₀).H (fun j => (F j).L), ∀ j, Differentiable ℝ (A.part j).M := by
  obtain ⟨φ,hφ⟩ := Factor.model F
  let K := fun j => (F j).realMap φ
  have hr : Criterion K j₀ w := h.image φ
  have hy (j : J) : (F j).H = (K j).H := hφ j univ
  have hz : (fun j => (F j).L) = (fun j => (K j).L) := funext (fun j => hφ j kept)
  constructor
  · intro j
    rw [hy,hy]
    exact profile_end ((K j).profile univ) ((K j₀).profile univ) (hr.common_M j)
  · let accepts := fun (a : ℝ) (b : J → ℝ) =>
      ∃ A : RealData w a b, ∀ j, Differentiable ℝ (A.part j).M
    change accepts (F j₀).H (fun j => (F j).L)
    rw [hy,hz]
    exact ⟨hr.data,fun j => ((K j).smooth kept).differentiable_one⟩

theorem power (h : Criterion F j₀ w) :
    (∑ j, w j * (exp (F j).L - 1)^2) ≤ (exp (F j₀).H - 1)^2 := by
  obtain ⟨A,_⟩ := h.realization.2
  exact A.exact_power

theorem power_eq_iff (h : Criterion F j₀ w) (hh : 0 < (F j₀).H) :
    ((∑ j, w j * (exp (F j).L - 1)^2) = (exp (F j₀).H - 1)^2) ↔
      RealData.activeWeight w (fun j => (F j).L) = 1 ∧
      ∀ j, 0 < w j → 0 < (F j).L → (F j).terminal := by
  obtain ⟨hH,A,hd⟩ := h.realization
  refine (A.equality hh hd).trans (and_congr_right fun _ => ?_)
  have he (j : J) : (F j).L = (F j₀).H ↔ (F j).terminal :=
    (iff_of_eq (congrArg ((F j).L = ·) (hH j).symm)).trans (F j).L_eq_H
  exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => he j

theorem strict (h : Criterion F j₀ w) (j : J) (hw : 0 < w j)
    (hl : 0 < (F j).L) (ht : ¬ (F j).terminal) :
    (∑ i, w i * (exp (F i).L - 1)^2) < (exp (F j₀).H - 1)^2 := by
  obtain ⟨hH,A,hd⟩ := h.realization
  have hu : (F j).L < (F j₀).H := lt_of_le_of_ne (A.part_le j)
    (fun he => ht ((F j).L_eq_H.mp (he.trans (hH j).symm)))
  exact A.strict_power j hw hl hu (hd j)

end Criterion

end EntropyIncrements.Gauss.Factors
