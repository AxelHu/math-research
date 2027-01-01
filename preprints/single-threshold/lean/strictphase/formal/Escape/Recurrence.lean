import RowWalk.ProjectionLaw
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Stable scalar recurrences for real operator orbits -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section Stable

open Polynomial

lemma decay_step {f : ℕ → ℂ} {z : ℂ} (hz : ‖z‖ < 1)
    (h : Tendsto (fun n ↦ f (n+1)-z*f n) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h
    ((1-‖z‖)*(ε/2)) (mul_pos (sub_pos.mpr hz) (by positivity)))
  have h₀ : ∀ k : ℕ, ‖f (N+k)‖ ≤ ‖z‖^k*‖f N‖ + ε/2 := by
    intro k
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hh := hN (N+k) (Nat.le_add_right ..)
      rw [dist_zero_right] at hh
      calc
        _ ≤ ‖f (N+k+1) - z*f (N+k)‖ + ‖z*f (N+k)‖ := norm_le_norm_sub_add ..
        _ ≤ (1-‖z‖)*(ε/2) + ‖z‖ * (‖z‖^k*‖f N‖ + ε/2) := by
          rw [norm_mul]
          exact add_le_add hh.le (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
        _ = _ := by rw [pow_succ]; ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).mul_const ‖f N‖
  rw [zero_mul] at ht
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/2 by positivity)))
  filter_upwards [eventually_ge_atTop (N+K)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  rw [dist_zero_right]
  exact lt_of_le_of_lt (h₀ k) (by linarith [hK k (by omega)])

def shift : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A scalar recurrence with all roots strictly inside a given circle.
Repeated roots can be removed one at a time. -/
theorem decay_of_roots {a : ℂ} (ha : a ≠ 0)
    (q : Polynomial ℂ) (hq : q ≠ 0) (hroot : ∀ z, q.IsRoot z → ‖z‖ < ‖a‖)
    (f : ℕ → ℂ) (h : aeval shift q f = 0) :
    Tendsto (fun n : ℕ ↦ a⁻¹^n * f n) atTop (𝓝 0) := by
  induction q using WellFounded.induction (measure (fun p : Polynomial ℂ ↦ p.natDegree)).wf
      generalizing f with
  | h q ih =>
    by_cases hd : q.degree = 0
    · have e := eq_C_of_degree_eq_zero hd
      rw [e,aeval_C,Module.algebraMap_end_apply] at h
      have hc : q.coeff 0 ≠ 0 := fun hc ↦ hq (by rw [e,hc,map_zero])
      have hf := (smul_eq_zero.mp h).resolve_left hc
      simp [hf]
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root q hd
    have hz' := hroot z hz
    obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hz
    have hr₀ : r ≠ 0 := fun e ↦ hq (by rw [hr,e,mul_zero])
    have hlt : r.natDegree < q.natDegree := by
      rw [hr,natDegree_mul (X_sub_C_ne_zero _) hr₀,natDegree_X_sub_C]
      omega
    have hr₁ : ∀ u, r.IsRoot u → ‖u‖ < ‖a‖ := by
      intro u hu
      apply hroot
      rw [hr,IsRoot,eval_mul,show r.eval u = 0 from hu,mul_zero]
    rw [hr,mul_comm,map_mul,Module.End.mul_apply] at h
    have ht := (ih r hlt hr₀ hr₁ _ h).const_mul a⁻¹
    rw [mul_zero] at ht
    apply decay_step (z := z/a) (by rw [norm_div,div_lt_one (norm_pos_iff.mpr ha)]; exact hz')
    convert ht using 1
    ext n
    rw [map_sub,aeval_X,aeval_C,LinearMap.sub_apply,Module.algebraMap_end_apply]
    change a⁻¹^(n+1)*f (n+1) - z/a*(a⁻¹^n*f n) = a⁻¹*(a⁻¹^n*(f (n+1)-z*f n))
    rw [pow_succ,div_eq_mul_inv]
    ring

end Stable

section Scalar

open Polynomial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {A : Module.End ℝ V} {a : ℝ} {q : Polynomial ℝ}

def orbitValue (A : Module.End ℝ V) (φ : V →ₗ[ℝ] ℝ) (x : V) (n : ℕ) : ℂ :=
  φ ((A^n) x)

omit [FiniteDimensional ℝ V] in
lemma shift_orbit (φ : V →ₗ[ℝ] ℝ) (x : V) (q : Polynomial ℝ) :
    aeval shift (q.map Complex.ofRealHom) (orbitValue A φ x) =
      orbitValue A φ (aeval A q x) := by
  induction q using Polynomial.induction_on with
  | C c =>
    ext n
    simp [Polynomial.map_C,aeval_C,Module.algebraMap_end_apply,orbitValue]
  | add p q hp hq =>
    rw [Polynomial.map_add,map_add,LinearMap.add_apply,hp,hq,map_add,LinearMap.add_apply]
    ext n
    simp [orbitValue]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ X,Polynomial.map_mul,Polynomial.map_X,map_mul,
      aeval_X,Module.End.mul_apply,map_mul,aeval_X,Module.End.mul_apply,ih]
    ext k
    simp [shift,orbitValue,pow_succ,Module.End.mul_apply]

/-- Vectors annihilated by the residual factor are negligible after rescaling. -/
theorem negligible (ha : a ≠ 0) (hq : q ≠ 0)
    (hr : ∀ z : ℂ, (q.map Complex.ofRealHom).IsRoot z → ‖z‖ < |a|)
    (hx : aeval A q x = 0) :
    Tendsto (fun n : ℕ ↦ a⁻¹^n • (A^n) x) atTop (𝓝 0) := by
  have scalar (φ : V →ₗ[ℝ] ℝ) :
      Tendsto (fun n : ℕ ↦ φ (a⁻¹^n • (A^n) x)) atTop (𝓝 0) := by
    have ht := decay_of_roots (a := (a:ℂ)) (by exact_mod_cast ha) _
      (Polynomial.map_ne_zero (f := Complex.ofRealHom) hq)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hr)
      (orbitValue A φ x) (by rw [shift_orbit,hx]; ext n; simp [orbitValue])
    have hh := (Complex.continuous_re.tendsto 0).comp ht
    simpa [Function.comp_def,orbitValue,←Complex.ofReal_inv,← Complex.ofReal_pow,
      ← Complex.ofReal_mul] using hh
  let e := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  have ht : Tendsto (fun n : ℕ ↦ e (a⁻¹^n • (A^n) x)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ scalar ((LinearMap.proj i).comp e.toLinearMap)
  simpa [Function.comp_def] using (e.symm.continuous.tendsto 0).comp ht

omit [FiniteDimensional ℝ V] in
lemma scalar_eval (hx : A x = a • x) (q : Polynomial ℝ) :
    aeval A q x = q.eval a • x := by
  induction q using Polynomial.induction_on with
  | C => rw [aeval_C,Module.algebraMap_end_apply,eval_C]
  | add p q hp hq => rw [map_add,LinearMap.add_apply,hp,hq,eval_add,add_smul]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,Module.End.mul_apply,aeval_X,hx,map_smul,
      eval_mul,eval_X,ih,smul_smul,mul_comm a]

end Scalar

end Escape
end
