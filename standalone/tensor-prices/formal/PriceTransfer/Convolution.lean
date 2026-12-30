module
public import PriceTransfer.Affinity
public import PriceTransfer.Fourier

@[expose] public section

/-!
# From projected Hellinger affinity to ordinary convolution

The estimates below apply to arbitrary finite abelian groups. Neither
complex coefficients nor a choice of a matrix basis is needed.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {A G : Type*} [Fintype A] [AddCommGroup A] [Fintype G] [DecidableEq G]
    [AddCommGroup G]

def conv (a b : A → ℝ) (v : A) := ∑ x, a x * b (v - x)

omit [Fintype G] [AddCommGroup A] [AddCommGroup G] in
lemma amplitude_le (p : A → G) (a : A → ℝ) (z : G) (ha : ∀ x, 0 ≤ a x) :
    amplitude p a z ≤ ∑ x with p x = z, a x := by
  exact Real.sqrt_le_iff.mpr
    ⟨sum_nonneg fun x _ => ha x, sum_sq_le_sq_sum_of_nonneg fun x _ => ha x⟩

theorem affinity_le (p : A →+ G) (a b : A → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (v : G) :
    affinity p p a b v ≤ ∑ w with p w = v, conv a b w := by
  refine (sum_le_sum (s := univ) (fun z _ =>
    mul_le_mul (amplitude_le p a z ha) (amplitude_le p b (v - z) hb)
      (amplitude_nonneg ..) (sum_nonneg fun x _ => ha x))).trans ?_
  simp only [sum_mul, conv]
  have hp : ∑ z, ∑ x with p x = z, a x * ∑ y with p y = v - z, b y =
      ∑ x, a x * ∑ y with p y = v - p x, b y := by
    rw [← sum_fiberwise univ p (fun x => a x * ∑ y with p y = v - p x, b y)]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [hp, sum_comm (s := univ.filter (fun w => p w = v))]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [mul_sum, sum_filter, sum_filter]
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ ?_
  intro y
  change _ = if p (y + x) = v then a x * b (y + x - x) else 0
  simp only [map_add, add_sub_cancel_right, eq_sub_iff_add_eq]

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma conv_prod (a b : I → A → ℝ) (w : I → A) :
    conv (fun x => ∏ i, a i (x i)) (fun x => ∏ i, b i (x i)) w =
      ∏ i, conv (a i) (b i) (w i) := by
  simp only [conv, Fintype.prod_sum (fun i t => a i t * b i (w i - t)),
    prod_mul_distrib, Pi.sub_apply]

lemma conv_one (a b : A → ℝ)
    (ha : ∑ x, a x ^ 2 ≤ 1) (hb : ∑ x, b x ^ 2 ≤ 1) (v : A) :
    conv a b v ≤ 1 := by
  have he : ∑ x, b (v - x) ^ 2 ≤ 1 :=
    (Equiv.sum_comp (Equiv.subLeft v) (fun y => b y ^ 2)).trans_le hb
  exact le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ a (fun x => b (v - x))).trans
    (by rw [one_pow]; exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) ha).trans he)) zero_le_one

lemma conv_nonzero [DecidableEq A] (a b : A → ℝ) {ε : ℝ}
    (ha : ∑ x, a x ^ 2 ≤ 1) (hb : ∑ x, b x ^ 2 ≤ 1)
    (ha' : ∑ x ∈ univ.erase 0, a x ^ 2 ≤ ε ^ 2)
    (hb' : ∑ x ∈ univ.erase 0, b x ^ 2 ≤ ε ^ 2)
    (hε : 0 ≤ ε) {v : A} (hv : v ≠ 0) :
    conv a b v ≤ 2 * ε := by
  have h0 : a 0 ^ 2 ≤ 1 := (single_le_sum (f := fun x => a x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ 0)).trans ha
  have hv' : b v ^ 2 ≤ ε ^ 2 := (single_le_sum (f := fun x => b x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hv, mem_univ v⟩)).trans hb'
  have he : ∑ x ∈ univ.erase 0, b (v - x) ^ 2 ≤ 1 :=
    (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans
      ((Equiv.sum_comp (Equiv.subLeft v) (fun y => b y ^ 2)).trans_le hb)
  rw [conv, ← sum_erase_add _ _ (mem_univ 0), sub_zero, two_mul]
  apply add_le_add
  · exact le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ a (fun x => b (v - x))).trans
      ((mul_le_mul ha' he (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq
        (mul_one _))) hε
  · exact le_of_sq_le_sq (by rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg _) h0).trans hv') hε

end
end PhasePrices.Transfer
