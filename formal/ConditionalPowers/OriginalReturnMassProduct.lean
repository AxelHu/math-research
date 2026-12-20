import ConditionalPowers.EntropyFromLabels

/-! Entropy of a finite sample vector from the marginal entropies.
One joint reading may identify at most B indices. Arbitrary dependence
of the marginal observations is allowed. -/

noncomputable section
open Real Finset
open scoped Classical
namespace ConditionalPowers.OriginalReturnInformation
open EntropyFromLabels

variable {I M : Type} [Fintype I] [Fintype M] [DecidableEq I]
  {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

omit [DecidableEq I] in
theorem label_mean (p : M → ℝ) {L : Type} [Fintype L] [DecidableEq L] (f : M → L)
    (u : L → ℝ) :
    (∑ b, p b * u (f b)) = ∑ l, labelMass p f l * u l := by
  simp only [labelMass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset L))]
  simp

theorem product_cost (f : M → ∀ i, J i) (r : ∀ i, J i → ℝ)
    (hr : ∀ i j, 0 ≤ r i j) (one : ∀ i, ∑ j, r i j = 1)
    {B : ℝ} (count : ∀ a, ((univ.filter fun b => f b = a).card : ℝ) ≤ B) :
    ∑ b, ∏ i, r i (f b i) ≤ B := by
  let c := fun a : (∀ i, J i) => ∏ i, r i (a i)
  have total : ∑ a, c a = 1 := by
    unfold c
    rw [← Fintype.prod_sum]
    simp [one]
  calc
    _ = ∑ a, labelMass (fun _ => 1) f a * c a := by
      simpa using label_mean (fun _ => 1) f c
    _ ≤ ∑ a, B * c a := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => hr i _)
      simpa [labelMass,←sum_filter] using count a
    _ = B := by rw [← mul_sum,total,mul_one]

theorem bounded_label_entropy (f : M → ∀ i, J i) {p : M → ℝ}
    (hp : ∀ b, 0 < p b) (hs : ∑ b, p b = 1) {B : ℝ} (pos : 0 < B)
    (count : ∀ a, ((univ.filter fun b => f b = a).card : ℝ) ≤ B) :
    (∑ b, sh (p b)) ≤ log B + ∑ i, ∑ j, sh (labelMass p (fun b => f b i) j) := by
  let r := fun i j => labelMass p (fun b => f b i) j
  have hr (i j) : 0 ≤ r i j :=
    sum_nonneg fun b _ => ite_nonneg (hp b).le le_rfl
  have seen (i b) : 0 < r i (f b i) := by
    apply lt_of_lt_of_le (hp b)
    have h := single_le_sum (f := fun a => if f a i = f b i then p a else 0)
      (fun a _ => ite_nonneg (hp a).le le_rfl) (mem_univ b)
    simpa only [if_true] using h
  have total (i) : ∑ j, r i j = 1 := (labelMass_total _ _).trans hs
  have cost := product_cost f r hr total count
  let c := fun b => ∏ i, r i (f b i)
  have row (b) :
      sh (p b) ≤ p b * log B - (∑ i, p b * log (r i (f b i))) + c b/B - p b := by
    have hpos : 0 < c b := prod_pos fun i _ => seen i b
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (div_pos hpos pos) (hp b))) (hp b).le
    rw [log_div (div_pos hpos pos).ne' (hp b).ne',log_div hpos.ne' pos.ne',
      mul_sub _ _ (1:ℝ),mul_div_cancel₀ _ (hp b).ne',mul_one] at h
    have eq : log (c b) = ∑ i, log (r i (f b i)) := log_prod (fun i _ => (seen i b).ne')
    rw [eq] at h
    rw [←mul_sum,sh]
    linarith
  have bound := sum_le_sum (s := univ) (fun b _ => row b)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←sum_div,←sum_mul,hs,one_mul] at bound
  have eqrow (i) : ∑ b, p b * log (r i (f b i)) = - ∑ j, sh (r i j) := by
    have eq := label_mean p (fun b => f b i) (fun j => log (r i j))
    simpa only [r,sh,neg_mul,sum_neg_distrib,neg_neg] using eq
  rw [sum_comm] at bound
  simp_rw [eqrow, sum_neg_distrib] at bound
  have low : (∑ b, c b)/B ≤ 1 := (div_le_one pos).mpr cost
  change (∑ b, sh (p b)) ≤ log B + ∑ i, ∑ j, sh (r i j)
  linarith

end ConditionalPowers.OriginalReturnInformation
