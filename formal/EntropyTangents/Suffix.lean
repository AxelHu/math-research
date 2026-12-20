import EntropyTangents.Window

/-!
A finite word law on Ω is disintegrated by a suffix label and a
single digit. No positivity assumption on the probability of a word
or of a suffix is needed. The later variables need only factor through
the current suffix label.
-/

noncomputable section

namespace EntropyTangents

open Finset
open scoped InnerProductSpace ComplexConjugate

variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
variable {q : ℕ} {w : Ω → ℝ}

def weighted (w : Ω → ℝ) (f : Ω → ℂ) : EuclideanSpace ℂ Ω :=
  WithLp.toLp 2 fun x => (Real.sqrt (w x) : ℂ) * f x

theorem weighted_sub (w : Ω → ℝ) (f g : Ω → ℂ) :
    weighted w f - weighted w g = weighted w (fun x => f x - g x) := by
  ext x
  simp only [weighted, PiLp.sub_apply, WithLp.ofLp_toLp, mul_sub]

theorem weighted_norm (hw : ∀ x, 0 ≤ w x) (f : Ω → ℂ) :
    ‖weighted w f‖^2 = ∑ x, w x * ‖f x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun x _ => ?_
  simp only [weighted, WithLp.ofLp_toLp, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw x)]

theorem weighted_inner (hw : ∀ x, 0 ≤ w x) (f g : Ω → ℂ) :
    ⟪weighted w f, weighted w g⟫_ℂ = ∑ x, (w x:ℂ) * (g x * conj (f x)) := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun x _ => ?_
  change (Real.sqrt (w x):ℂ) * g x * conj ((Real.sqrt (w x):ℂ) * f x) = _
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (hw x)]

structure Suffix (q : ℕ) (w : Ω → ℝ) (S : Type*) [Fintype S] [DecidableEq S] where
  tail : Ω → S
  digit : Ω → ℕ
  valid : ∀ x, digit x ∈ range q
  mass : S → ℝ
  law : S → ℕ → ℝ
  mass_nonneg : ∀ s, 0 ≤ mass s
  nonneg : ∀ s, ∀ r ∈ range q, 0 ≤ law s r
  normalized : ∀ s, ∑ r ∈ range q, law s r = 1
  fiber : ∀ s, ∀ r ∈ range q,
    ∑ x with (tail x, digit x) = (s,r), w x = mass s * law s r
  phase : S → ℕ → ℂ
  mean_zero : ∀ s, ∑ r ∈ range q, phase s r = 0
  unit : ∀ s, ∀ r ∈ range q, ‖phase s r‖ = 1

namespace Suffix

variable (a : Suffix q w S)

def value (x : Ω) := a.phase (a.tail x) (a.digit x)
def avg (s : S) := ∑ r ∈ range q, (a.law s r:ℂ) * a.phase s r
def cost := ∑ s, a.mass s * (Real.log q + ∑ r ∈ range q, a.law s r * Real.log (a.law s r))
def z := weighted w a.value
def m := weighted w (a.avg ∘ a.tail)

theorem expectation (F : S → ℕ → ℂ) :
    ∑ x, (w x : ℂ) * F (a.tail x) (a.digit x) =
      ∑ s, (a.mass s:ℂ) * ∑ r ∈ range q, (a.law s r:ℂ) * F s r := by
  have ht : ∀ x ∈ (univ : Finset Ω), (a.tail x, a.digit x) ∈ univ ×ˢ range q :=
    fun x _ => mem_product.mpr ⟨mem_univ _, a.valid x⟩
  rw [← sum_fiberwise_of_maps_to (g := fun x => (a.tail x, a.digit x)) ht,
    sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, ← a.fiber s r hr,
    Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (mem_filter.mp hx).2
  rw [h₁, h₂]

theorem conditional_zero (hw : ∀ x, 0 ≤ w x) (v : S → ℂ) :
    ⟪weighted w (v ∘ a.tail), a.z - a.m⟫_ℂ = 0 := by
  rw [z, m, weighted_sub, weighted_inner hw]
  rw [show (∑ x, (w x:ℂ) * ((a.value x - (a.avg ∘ a.tail) x) *
        conj ((v ∘ a.tail) x))) = _ from
    a.expectation (fun s r => (a.phase s r - a.avg s) * conj (v s))]
  refine sum_eq_zero fun s _ => ?_
  have hn : ∑ r ∈ range q, (a.law s r:ℂ) = 1 := by
    rw [← Complex.ofReal_sum, a.normalized s, Complex.ofReal_one]
  simp only [← mul_assoc, ← sum_mul, mul_sub, sum_sub_distrib, hn, one_mul]
  rw [avg, sub_self, zero_mul]

theorem variance (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1) :
    ‖a.z - a.m‖^2 ≤ 1 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    a.m (a.z - a.m) (a.conditional_zero hw a.avg)
  rw [add_sub_cancel, ← sq, ← sq, ← sq] at h
  have hz : ‖a.z‖^2 = 1 := by
    rw [z, weighted_norm hw]
    simpa only [value, a.unit _ _ (a.valid _), one_pow, mul_one] using hn
  linarith [sq_nonneg ‖a.m‖]

theorem drift_cost (hq : 0 < q) (hw : ∀ x, 0 ≤ w x) :
    ‖a.m‖^2 ≤ 4*a.cost := by
  have he : (∑ x, w x * ‖(a.avg ∘ a.tail) x‖^2) =
      ∑ s, a.mass s * ‖a.avg s‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Function.comp_apply]
    rw [a.expectation (fun s _ => ((‖a.avg s‖^2 : ℝ):ℂ))]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul, ← Complex.ofReal_sum, a.normalized s, Complex.ofReal_one, one_mul]
  rw [m, weighted_norm hw, he, cost, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (drift_digits hq (a.law s) (a.phase s)
    (a.nonneg s) (a.normalized s) (a.mean_zero s)
    (fun r hr => (a.unit s r hr).le)) (a.mass_nonneg s)

end Suffix

end EntropyTangents
