import Mathlib.Analysis.RCLike.Basic
import CutOverlaps.HistoryDirectGerms
import Mathlib.Algebra.Polynomial.BigOperators

/-! Scalar extension of #246, DirectMonomials. -/

noncomputable section

open Set Module Polynomial

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [RCLike 𝕜]

variable {K : Set 𝕜} {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- A function whose Taylor coefficients vanish off a finite set is a
polynomial of the indicated degree on the connected set. -/
theorem polynomial_of_finite_jets {f : 𝕜 → 𝕜} (hc : IsPreconnected K)
    (hz : (0 : 𝕜) ∈ K) (hf : AnalyticOnNhd 𝕜 f K) (A : Finset ℕ)
    (ha : ∀ j, j ∉ A → iteratedDeriv j f 0 = 0) (n : ℕ) (hn : ∀ j ∈ A, j ≤ n) :
    ∃ P : 𝕜[X], P.natDegree ≤ n ∧ ∀ x ∈ K, P.eval x = f x := by
  let c := fun j => iteratedDeriv j f 0 / j.factorial
  let P := ∑ j ∈ A, C (c j) * X ^ j
  let b := fun j (x : 𝕜) => c j * x ^ j
  have hb (j : ℕ) (x : 𝕜) : AnalyticAt 𝕜 (b j) x :=
    analyticAt_const.mul (analyticAt_id.pow j)
  have hA : AnalyticOnNhd 𝕜 (fun x => ∑ j ∈ A, b j x) K := by
    intro x _
    exact Finset.analyticAt_fun_sum A fun j _ => hb j x
  have he : EqOn (fun x => ∑ j ∈ A, b j x) f K := by
    apply eqOn_of_jets hc hz hA hf
    intro i
    rw [iteratedDeriv_fun_sum (fun j _ => (hb j 0).contDiffAt)]
    simp only [b, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    by_cases hi : i ∈ A
    · simp [hi, c, Nat.factorial_ne_zero]
    · simp [hi, ha i hi]
  refine ⟨P, natDegree_sum_le_of_forall_le _ _ (fun j hj =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (hn j hj))), ?_⟩
  intro x hx
  simpa [P, eval_finset_sum, b] using he hx

namespace GermFields

variable (G : GermFields K V) [FiniteDimensional 𝕜 V]

/-- The active degrees are simultaneously an exact list of monomials
realized on K and a bound on every element of the invariant space. -/
theorem dilation_monomials [Nontrivial V] (hc : IsPreconnected K)
    (hu : UniqueDiffOn 𝕜 K) (hz : (0 : 𝕜) ∈ K) (S : V →ₗ[𝕜] V)
    (a : 𝕜) (ha : a ≠ 0) (ha' : ‖a‖ < 1)
    (hs : ∀ v x, x ∈ K → G.f (S v) x = G.f v (a*x) / a) :
    ∃ n : ℕ, (∀ v, ∃ P : 𝕜[X], P.natDegree ≤ n ∧ ∀ x ∈ K, P.eval x = G.f v x) ∧
      (∃ v, ∀ x ∈ K, G.f v x = x ^ n) ∧
      ((∃ v, G.f v 0 ≠ 0) → ∃ v, ∀ x ∈ K, G.f v x = 1) := by
  obtain ⟨A, hm, hspect⟩ := G.dilation_coordinates hc hu hz S a ha ha' hs
  have hmono (j : ℕ) (hj : j ∈ A) : ∃ v, ∀ x ∈ K, G.f v x = x ^ j := by
    obtain ⟨v, hv⟩ := hspect (fun i => if i = j then j.factorial else 0)
    have he : EqOn (G.f v) (fun x => x ^ j) K := by
      apply eqOn_of_jets hc hz (G.analytic v) (fun _ _ => analyticAt_id.pow j)
      intro i
      change iteratedDeriv i (G.f v) 0 = iteratedDeriv i (fun x : 𝕜 => x ^ j) 0
      rw [iteratedDeriv_fun_pow_zero]
      change G.jet hu hz i v = _
      rw [hv]
      by_cases he : i = j
      · simp [he, hj]
      · simp [he]
    exact ⟨v, fun _ hx => he hx⟩
  have hne : A.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    by_contra he
    apply hv
    apply G.jet_separates hc hu hz
    intro j
    have h : G.jet hu hz j = 0 := not_ne_iff.mp (fun hj => he ⟨j, (hm j).mpr hj⟩)
    rw [h, LinearMap.zero_apply]
  refine ⟨A.max' hne, ?_, hmono _ (A.max'_mem hne), ?_⟩
  · intro v
    apply polynomial_of_finite_jets hc hz (G.analytic v) A _ _ (fun j hj => A.le_max' j hj)
    intro j hj
    have h : G.jet hu hz j = 0 := not_ne_iff.mp (mt (hm j).mpr hj)
    exact congrArg (fun T : Dual 𝕜 V => T v) h
  · rintro ⟨v, hv⟩
    have h₀ : 0 ∈ A := by
      apply (hm 0).mpr
      intro he
      apply hv
      have h : iteratedDeriv 0 (G.f v) 0 = 0 := congrArg (fun T : Dual 𝕜 V => T v) he
      simpa using h
    simpa using hmono 0 h₀

end GermFields

end CutOverlaps.History.Direct
