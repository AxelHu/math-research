import EntropyIncrements.GaussPair

/-!
# Separating the linear part of the averaged score

The second-order contraction is isolated in a hypothesis here. Only the
second argument needs to have mean zero. The unused constant component
in the first argument can only increase our upper bound.
-/

noncomputable section
open MeasureTheory Finset
namespace EntropyIncrements.Gauss.Correlated

theorem cs_add {a b c d x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*d) :
    (x+y)^2 ≤ (a+c)*(b+d) := by
  have h : 2*x*y ≤ a*d+b*c := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg (a*d-b*c),
      mul_le_mul hx hy (sq_nonneg y) (mul_nonneg ha hb)]
  linarith only [hx, hy, h]

theorem cs_sum {Ω : Type*} [Fintype Ω] {a b x : Ω → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, (x i)^2 ≤ a i * b i) :
    (∑ i, x i)^2 ≤ (∑ i, a i) * ∑ i, b i := by
  classical
  suffices ∀ s : Finset Ω, (∑ i ∈ s, x i)^2 ≤
      (∑ i ∈ s, a i) * ∑ i ∈ s, b i from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact cs_add (ha i) (hb i) (sum_nonneg (fun j _ => ha j))
      (sum_nonneg (fun j _ => hb j)) (hx i) ih

def residual (f : ℝ → ℝ) (x : ℝ) := f x - mom f * x

variable {f g : ℝ → ℝ}

theorem residual_mem (hf : MemLp f 2 std) : MemLp (residual f) 2 std :=
  hf.sub (std_mem.const_mul _)

theorem residual_mean (hf : MemLp f 2 std) (h : (∫ x, f x ∂std) = 0) :
    (∫ x, residual f x ∂std) = 0 := by
  simp only [residual]
  rw [integral_sub (hf.integrable (by norm_num))
    ((std_mem.const_mul _).integrable (by norm_num)), h, integral_const_mul, std_id]
  ring

theorem residual_mom (hf : MemLp f 2 std) : mom (residual f) = 0 := by
  have hi : Integrable (fun x => f x*x) std := hf.integrable_mul std_mem
  unfold mom
  simp only [residual, sub_mul, mul_assoc, ← sq]
  rw [integral_sub hi (std_mem.integrable_sq.const_mul _), integral_const_mul, std_sq]
  simp [mom]

theorem norm2_residual (hf : MemLp f 2 std) :
    norm2 (residual f) = norm2 f - mom f ^ 2 := by
  have hi : Integrable (fun x => f x*x) std := hf.integrable_mul std_mem
  calc
    _ = ∫ x, (f x^2 - (2*mom f)*(f x*x)) + (mom f)^2 * x^2 ∂std := by
      apply integral_congr_ae
      filter_upwards with x
      unfold residual
      ring
    _ = _ := by
      have ht : Integrable (fun x => f x^2 - (2*mom f)*(f x*x)) std :=
        hf.integrable_sq.sub (hi.const_mul _)
      rw [integral_add ht
          (std_mem.integrable_sq.const_mul _), integral_sub hf.integrable_sq (hi.const_mul _),
          integral_const_mul, integral_const_mul, std_sq]
      unfold mom norm2
      ring

/-- The square of the contraction factor is the fourth power of the correlation. -/
def Contracts (B : Pair) : Prop :=
  ∀ f g : ℝ → ℝ, MemLp f 2 std → MemLp g 2 std →
    (∫ x, f x ∂std) = 0 → mom f = 0 →
    cross B f g ^ 2 ≤ (B.ρ^2)^2 * norm2 f * norm2 g

theorem split_cross (B : Pair) (hf : MemLp f 2 std) (hg : MemLp g 2 std) :
    cross B (residual g) (residual f) + mom f * (B.ρ * mom g) = cross B f g := by
  rw [cross_symm B (residual_mem hg) (residual_mem hf)]
  have h : cross B (residual f) (residual g) = cross B f (residual g) := by
    change cross B (fun x => f x - mom f*x) (residual g) = _
    rw [cross_sub_left B hf (std_mem.const_mul _) (residual_mem hg),
      cross_mul_left, id_cross B (residual_mem hg), residual_mom hg]
    ring
  rw [h]
  unfold residual
  rw [cross_sub_right B hf hg (std_mem.const_mul _), cross_mul_right, cross_id B hf]
  ring

theorem cross_sq_refined (B : Pair) (hB : Contracts B) (hf : MemLp f 2 std)
    (hg : MemLp g 2 std) (h0 : (∫ x, g x ∂std) = 0) :
    cross B f g ^ 2 ≤
      norm2 f * ((B.ρ^2)^2 * norm2 (residual g) + B.ρ^2 * mom g ^ 2) := by
  have h := hB _ _ (residual_mem hg) (residual_mem hf)
    (residual_mean hg h0) (residual_mom hg)
  rw [mul_comm _ (norm2 (residual f))] at h
  have he : (mom f * (B.ρ * mom g))^2 ≤ (mom f)^2 * (B.ρ^2 * mom g ^ 2) := by
    rw [mul_pow, mul_pow]
  have hc := cs_add (norm2_nonneg _) (mul_nonneg (sq_nonneg _) (norm2_nonneg _))
    (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)) h he
  rwa [split_cross B hf hg, norm2_residual hf, sub_add_cancel] at hc

end EntropyIncrements.Gauss.Correlated
