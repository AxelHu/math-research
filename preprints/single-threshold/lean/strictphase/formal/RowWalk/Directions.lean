import RowWalk.Tests

/-! # Constructing a rank one limit from the logarithmic test -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Choice

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}
    [MeasurableSingletonClass L] [IsProbabilityMeasure p]
open Projection

omit [FiniteDimensional ℝ V] in
theorem all_areas {B : Action V} {a : ℝ} (h : Width B a) (x y : V) :
    area (B x) (B y) ≤ a * area x y := by
  by_cases hx : x = 0
  · simp [hx,area]
  have hs (z u : V) : area (‖x‖ • z) u = ‖x‖ * area z u := by
    simpa only [one_smul,mul_one] using area_scale (norm_nonneg x) zero_le_one z u
  have ht := mul_le_mul_of_nonneg_left (h.ratio (normalized hx) y) (norm_nonneg x)
  rwa [← hs,← map_smul,recover_norm,mul_left_comm _ a,← hs,recover_norm] at ht

/-- Uniform gap, without a uniform choice of the favorable word. -/
theorem Test.improve (b : Test p T n) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x : V, x ≠ 0 → ∃ w : Word L n,
      b.a w * ‖x‖^2 ≤ q * ‖walk T w x‖^2 := by
  let δ := (2*b.level - mean p (fun w ↦ log (b.a w)))/2
  have hp : 0 < δ := half_pos (sub_pos.mpr b.gap)
  refine ⟨Real.exp (-δ),exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp),?_⟩
  intro x hx
  obtain ⟨w,hw⟩ : ∃ w, changeLog T b.a (normalize x) (normalize x) w ≤ -δ := by
    by_contra! hh
    have hm := (mean_le p (fun w ↦ (hh w).le)).trans
      (b.estimate (normalized hx) (normalized hx))
    rw [mean_const] at hm
    dsimp [δ] at hp hm
    linarith
  refine ⟨w,?_⟩
  have he := Real.exp_le_exp.mpr hw
  rw [changeLog,Real.exp_sub,Real.exp_sub,exp_log (b.positive w),
    exp_log (norm_pos _ (normalized hx)),div_div,← sq] at he
  have hq := (div_le_iff₀ (pow_pos (norm_pos (walk T w) (normalized hx)) 2)).mp he
  have hscale : ‖walk T w x‖ = ‖x‖ * ‖walk T w (normalize x)‖ := by
    conv_lhs => rw [← recover_norm x,map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  rw [hscale,mul_pow,mul_comm (‖x‖^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)

end Choice

section Greedy

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*}
    {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
open Irreducible

def plain (T : L → Action V) (i : L) := (T i).toLinearMap

omit [FiniteDimensional ℝ V] in
lemma prepend (T : L → Action V) (w : Word L n) (src : List L) :
    ∃ v : List L, ∀ x, product (plain T) v x = walk T w (product (plain T) src x) := by
  induction n generalizing src with
  | zero => exact ⟨src, fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih (Fin.tail w) (w 0 :: src)
    exact ⟨v,hv⟩

variable [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]

theorem Test.flatten (b : Test p T n) (hx : ‖x‖ = 1) :
    ∃ (q : ℝ) (w : ℕ → List L), 0 < q ∧ q < 1 ∧ ∀ k,
      let B := product (plain T) (w k)
      B x ≠ 0 ∧ ∀ y z, area (B y) (B z) ≤ q^k * ‖B x‖^2 * area y z := by
  obtain ⟨q,hq,hu,select⟩ := b.improve
  have aux (k : ℕ) : ∃ w : List L,
      let B := product (plain T) w
      B x ≠ 0 ∧ ∀ y z, area (B y) (B z) ≤ q^k * ‖B x‖^2 * area y z := by
    induction k with
    | zero =>
      refine ⟨[],norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero),fun y z ↦ ?_⟩
      simp [Irreducible.product,hx]
    | succ k ih =>
      obtain ⟨w,hn,hw⟩ := ih
      let P := product (plain T) w
      obtain ⟨v,hv⟩ := select (P x) hn
      obtain ⟨r,hr⟩ := prepend T v w
      refine ⟨r,?_,fun y z ↦ ?_⟩
      · rw [hr]
        exact (walk T v).map_ne_zero_iff.mpr hn
      rw [hr,hr,hr]
      change area (walk T v (P y)) (walk T v (P z)) ≤ q^(k+1) * ‖walk T v (P x)‖^2 * _
      calc
        _ ≤ b.a v * area (P y) (P z) := all_areas (b.major v) _ _
        _ ≤ b.a v * (q^k * ‖P x‖^2 * area y z) :=
          mul_le_mul_of_nonneg_left (hw y z) (b.positive v).le
        _ = q^k * (b.a v * ‖P x‖^2) * area y z := by ring
        _ ≤ q^k * (q * ‖walk T v (P x)‖^2) * area y z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (pow_nonneg hq.le _))
            (area_nonneg y z)
        _ = _ := by rw [pow_succ q,← mul_assoc]
  choose w hw using aux
  exact ⟨q,w,hq,hu,hw⟩

end Greedy

section Narrow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}

lemma area_limit {x y : ℕ → V} {s t : V}
    (hx : Tendsto x atTop (𝓝 s)) (hy : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun k ↦ area (x k) (y k)) atTop (𝓝 (area s t)) :=
  (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub ((hx.inner (𝕜 := ℝ) hy).pow 2)).sqrt

theorem rank_line (B : V →L[ℝ] V) (hb : ‖B‖ = 1)
    (h : ∀ y z, area (B y) (B z) = 0) :
    ∃ (f : V →ₗ[ℝ] ℝ) (z : V), f ≠ 0 ∧ z ≠ 0 ∧ ∀ x, B x = f x • z := by
  obtain ⟨u,hu⟩ : ∃ u, B u ≠ 0 := by
    by_contra! hh
    have e : B = 0 := ContinuousLinearMap.ext fun x ↦ hh x
    simp [e] at hb
  let z := normalize (B u)
  have hz : ‖z‖ = 1 := normalized hu
  let f := (innerₗ V z).comp B.toLinearMap
  have hr (x : V) : B x = f x • z := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    change ‖B x - inner ℝ z (B x) • z‖ = 0
    rw [residual hz]
    have hs := area_scale (inv_nonneg.mpr (norm_nonneg (B u))) zero_le_one (B u) (B x)
    rw [one_smul,h,mul_zero] at hs
    exact hs
  have hf : f ≠ 0 := by
    intro he
    apply hu
    rw [hr u,he,LinearMap.zero_apply,zero_smul]
  exact ⟨f,z,hf,norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero),hr⟩

lemma eval_tends {B : V →L[ℝ] V} {A : ℕ → V →L[ℝ] V}
    (h : Tendsto A atTop (𝓝 B)) (x : V) :
    Tendsto (fun k ↦ A k x) atTop (𝓝 (B x)) := by
  have hc : Continuous (fun R : V →L[ℝ] V ↦ R x) := by fun_prop
  exact (hc.tendsto B).comp h

end Narrow

section Line

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}
    [MeasurableSingletonClass L] [IsProbabilityMeasure p]
open Projection
open Irreducible

/-- No proximal product is needed as a separate input once a block passes. -/
theorem Test.rank_limit (b : Test p T n) (hx : ‖x‖ = 1) :
    RankOneLimit (plain T) := by
  obtain ⟨q,w,hq,hu,h⟩ := b.flatten hx
  let C := fun k ↦ LinearMap.toContinuousLinearMap (product (plain T) (w k))
  let c := fun k ↦ ‖C k‖⁻¹
  let R := fun k ↦ c k • C k
  have hn (k) : 0 < ‖C k‖ := by
    apply norm_pos_iff.mpr
    intro hb
    apply (h k).1
    change C k x = 0
    rw [hb,ContinuousLinearMap.zero_apply]
  have hc (k) : 0 < c k := inv_pos.mpr (hn k)
  have norm_one (k) : ‖R k‖ = 1 := by
    rw [show R k = c k • C k from rfl,norm_smul,Real.norm_of_nonneg (hc k).le]
    exact inv_mul_cancel₀ (hn k).ne'
  have shrink (k : ℕ) (y z : V) :
      area (R k y) (R k z) ≤ q^k * ‖R k x‖^2 * area y z := by
    change area (c k • C k y) (c k • C k z) ≤ q^k * ‖c k • C k x‖^2 * _
    rw [area_scale (hc k).le (hc k).le,norm_smul,Real.norm_of_nonneg (hc k).le]
    apply (mul_le_mul_of_nonneg_left ((h k).2 y z) (mul_self_nonneg (c k))).trans
    change c k * c k * (q^k * ‖C k x‖^2 * area y z) ≤ _
    exact le_of_eq (by ring)
  letI : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  obtain ⟨B,hB,j,hj,hlim⟩ := (isCompact_sphere (0 : V →L[ℝ] V) 1).tendsto_subseq
    (x := R) (fun k ↦ by simpa [Metric.mem_sphere] using norm_one k)
  have unit : ‖B‖ = 1 := by simpa [Metric.mem_sphere] using hB
  have flat (y z : V) : area (B y) (B z) = 0 := by
    have l₁ := area_limit (eval_tends hlim y) (eval_tends hlim z)
    have l₂ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hu).comp
      hj.tendsto_atTop).mul ((eval_tends hlim x).norm.pow 2)).mul_const (area y z)
    have hb := le_of_tendsto_of_tendsto' l₁ l₂ (fun k ↦ shrink (j k) y z)
    simp only [zero_mul] at hb
    exact le_antisymm hb (area_nonneg _ _)
  obtain ⟨f,z,hf,hz,hb⟩ := rank_line B unit flat
  refine ⟨w ∘ j,c ∘ j,f,z,fun k ↦ hc (j k),hf,hz,fun y ↦ ?_⟩
  rw [← hb]
  exact eval_tends hlim y

end Line

end RowWalk
end
