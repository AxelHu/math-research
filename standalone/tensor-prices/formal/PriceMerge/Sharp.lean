module

public import PriceMerge.Aggregate

/-!
# Tests of sharpness on the one-vacancy layer

With one vacancy the adjacent merge operator is exactly f(i)+f(i+1).
Alternating unit signs concentrate all the error in one edge on an odd
cycle. A linear ramp with alternating signs spreads that error uniformly.
These examples concern the combinatorial recovery estimate alone.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset

variable {m : ℕ}

/-- The coefficient of a subset missing just i is f(i). -/
def vacancy (f : Fin m → ℤ) (S : Sites m) : ℤ :=
  ∑ i, if S = univ.erase i then f i else 0

theorem erase_site_injective : Function.Injective (fun i : Fin m => univ.erase i) := by
  intro i j he
  change univ.erase i = univ.erase j at he
  by_contra hn
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hn,mem_univ _⟩
  rw [← he] at hi
  exact notMem_erase _ _ hi

theorem vacancy_erase (f : Fin m → ℤ) (i : Fin m) : vacancy f (univ.erase i) = f i := by
  rw [vacancy,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  rw [ite_eq_right (fun h => hj (erase_site_injective h.symm))]

theorem vacancy_zero (f : Fin m → ℤ) (S : Sites m)
    (hs : ∀ i, S ≠ univ.erase i) : vacancy f S = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (hs i)

theorem vacancy_supported {A : ℕ → Prop} (f : Fin (m+1) → ℤ) (ha : A m) :
    Supported A (vacancy f) := by
  intro S hn
  by_cases he : ∃ i, S = univ.erase i
  · obtain ⟨i,rfl⟩ := he
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]
    exact ha
  exact (hn (vacancy_zero f S (not_exists.mp he))).elim

theorem vacancy_sum (f : Fin m → ℤ) :
    ∑ S ∈ proper m, |weighted (fun _ => 1) (vacancy f) S| = ∑ i, |(f i : ℝ)| := by
  let U : Finset (Sites m) := univ.image fun i => univ.erase i
  have hu : U ⊆ proper m := by
    intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    exact notMem_erase i univ (he.symm ▸ mem_univ i)
  rw [← sum_subset hu]
  · unfold U
    rw [sum_image erase_site_injective.injOn]
    simp only [weighted,vacancy_erase,one_mul]
  intro S _ hn
  have hh (i) : S ≠ univ.erase i :=
    fun he => hn (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)
  simp [weighted,vacancy_zero f S hh]

theorem vacancy_slice (f : Fin m → ℤ) (D : Sites m) (i : Fin m) :
    slice (weighted (fun _ => 1) (vacancy f)) D i = if D = univ then (f i : ℝ) else 0 := by
  by_cases hd : D = univ
  · subst D
    simp [slice,weighted,vacancy_erase]
  rw [ite_eq_right hd]
  by_cases hi : i ∈ D
  · have hh (j : Fin m) : D.erase i ≠ univ.erase j := by
      intro he
      have hij : i = j := by
        by_contra hn
        have hk : i ∈ univ.erase j := mem_erase.mpr ⟨hn,mem_univ _⟩
        rw [← he] at hk
        exact notMem_erase _ _ hk
      subst j
      apply hd
      rw [← insert_erase hi,he,insert_erase (mem_univ _)]
    simp [slice,hi,weighted,vacancy_zero f _ hh]
  simp [slice,hi]

theorem vacancy_merge (hm : 1 < m+1) (f : Fin (m+1) → ℤ) (a : Fin (m+1)) :
    mass (fun _ => 1) (merge a (vacancy f)) = |(f a : ℝ) + (f (a+1) : ℝ)| := by
  rw [← error_eq_mass,sum_eq_single_of_mem univ (mem_univ _)]
  · rw [← slice_edge hm _ (mem_univ _)]
    simp only [vacancy_slice,ite_true]
  intro D _ hd
  by_cases ha : a ∈ D
  · rw [← slice_edge hm _ ha]
    simp [vacancy_slice,hd]
  simp [errorAt,ha]

/-- The factor m/2 multiplying the sum of merge masses is attained in
every odd ambient size m greater than one. -/
theorem sharp_sum (hm : 1 < m+1) (he : Even m) :
    ∃ z : Vec (m+1), Supported (fun r => r = m) z ∧
      (∑ S ∈ proper (m+1), |weighted (fun _ => 1) z S|) = ((m+1 : ℕ) : ℝ) ∧
      (∑ a, mass (fun _ => 1) (merge a z)) = 2 := by
  let f : Fin (m+1) → ℤ := fun i => (-1)^i.val
  refine ⟨vacancy f,vacancy_supported f rfl,?_,?_⟩
  · rw [vacancy_sum]
    simp [f,abs_pow]
  rw [sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
  · rw [vacancy_merge hm]
    simp [f,he.neg_one_pow]
    norm_num
  intro i _ hi
  rw [vacancy_merge hm]
  simp [f,Fin.val_add_one_of_lt ((Fin.le_last i).lt_of_ne hi),pow_succ]

/-- If odd active orders are allowed, an even ambient cycle carries
a nonzero alternating coefficient vector killed by every merge. -/
theorem odd_order_kernel (hm : 1 < m+1) (ho : Odd m) :
    ∃ z : Vec (m+1), Supported (fun r => r = m) z ∧
      (∑ S ∈ proper (m+1), |weighted (fun _ => 1) z S|) = ((m+1 : ℕ) : ℝ) ∧
      ∀ a, merge a z = 0 := by
  let f : Fin (m+1) → ℤ := fun i => (-1)^i.val
  refine ⟨vacancy f,vacancy_supported f rfl,?_,?_⟩
  · rw [vacancy_sum]
    simp [f,abs_pow]
  intro i
  have he : mass (fun _ => 1) (merge i (vacancy f)) = 0 := by
    rw [vacancy_merge hm]
    rcases (Fin.le_last i).eq_or_lt with hi | hi
    · subst i
      simp [f,ho.neg_one_pow]
    simp [f,Fin.val_add_one_of_lt hi,pow_succ]
  funext S
  have hw := weight_le_mass (fun _ => 1) (merge i (vacancy f)) S
  rw [he] at hw
  simpa only [weighted,one_mul,Int.cast_eq_zero,Pi.zero_apply] using abs_nonpos_iff.mp hw

theorem ramp_sum (he : Even m) :
    ∑ i ∈ range (m+1), |(m : ℝ)+1 - 2*i| = (((m : ℝ)+1)^2+1)/2 := by
  obtain ⟨k,rfl⟩ := he
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k.succ + k.succ + 1 = k+k+1+1+1 by omega,sum_range_succ,sum_range_succ']
    have hmid (i : ℕ) :
        ((k.succ + k.succ : ℕ) : ℝ)+1 - 2*((i+1 : ℕ) : ℝ) =
          ((k+k : ℕ) : ℝ)+1 - 2*i := by push_cast; ring
    simp only [hmid,ih]
    rw [abs_of_nonneg (by push_cast; linarith : 0 ≤
      ((k.succ+k.succ : ℕ) : ℝ)+1 - 2*((0 : ℕ) : ℝ)),
      abs_of_nonpos (by push_cast; linarith :
        ((k+k : ℕ) : ℝ)+1 - 2*((k+k+1 : ℕ) : ℝ) ≤ 0)]
    push_cast
    ring

/-- With a uniform bound of two per merge the recovered mass can
already be (n²+1)/2 in n odd sites. Thus the quadratic order of
`proper_of_merges` cannot be improved, even on a single active layer. -/
theorem uniform_lower_example (hm : 1 < m+1) (he : Even m) :
    ∃ z : Vec (m+1), Supported (fun r => r = m) z ∧
      (∑ S ∈ proper (m+1), |weighted (fun _ => 1) z S|) = (((m : ℝ)+1)^2+1)/2 ∧
      ∀ a, mass (fun _ => 1) (merge a z) = 2 := by
  let f : Fin (m+1) → ℤ := fun i => (-1)^i.val * ((m : ℤ)+1-2*i.val)
  refine ⟨vacancy f,vacancy_supported f rfl,?_,?_⟩
  · rw [vacancy_sum,← ramp_sum he,← Fin.sum_univ_eq_sum_range]
    simp [f,abs_mul,abs_pow]
  intro i
  rw [vacancy_merge hm]
  rcases (Fin.le_last i).eq_or_lt with hi | hi
  · subst i
    simp [f,he.neg_one_pow]
    rw [show (m : ℝ)+1-2*m + (m+1) = 2 by ring]
    norm_num
  simp only [f,Fin.val_add_one_of_lt hi,pow_succ]
  push_cast
  rw [show (-1 : ℝ)^i.val * ((m : ℝ)+1-2*i.val) +
      (-1)^i.val * -1 * (m+1-2*(i.val+1 : ℝ)) = (-1)^i.val * 2 by ring]
  norm_num [abs_mul,abs_pow]

end PhasePrices.Merge
