import RealMultipliers.WeightWords

/-! Weighted estimates for products of local observations. Only changed
windows are counted. Either side of a pair may provide the weight. -/

noncomputable section
namespace RealMultipliers.Discount
open Blocks Finset

variable {ι : Type*} [DecidableEq ι] {u v : List ι} {k : ℕ} {p : ℕ → ℝ}

def edit (u v : List ι) (i : ℕ) : ℝ :=
  if u[i % u.length]? = v[i % u.length]? then 0 else 1

def event (u v : List ι) (k i : ℕ) : ℝ :=
  if block u k i = block v k i then 0 else 1

theorem edit_cycle (u v : List ι) : Cycle u.length (edit u v) := by
  unfold edit
  constructor
  · intro i; split <;> norm_num
  · intro i; split <;> norm_num
  · intro i; rw [Nat.add_mod_left]

theorem edit_sum (u v : List ι) : ∑ i ∈ range u.length, edit u v i = changes u v := by
  unfold changes
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  simp [edit, Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem witness (he : u.length = v.length) {i : ℕ} (hi : i < u.length)
    (hevt : 0 < event u v (k+1) i) : ∃ j ≤ k, edit u v (i+j) = 1 := by
  by_contra! h
  have ha := cyclic_agree (j := k+1) he hi (fun b hb => by
    by_contra hh
    exact h b (Nat.le_of_lt_succ hb) (if_neg hh))
  unfold event block at hevt
  rw [ha, if_pos rfl] at hevt
  exact lt_irrefl _ hevt

theorem edit_cost (he : u.length = v.length) (hp : Cycle u.length p) (k : ℕ) :
    ∑ i ∈ range u.length, charge p i k * event u v (k+1) i ≤
      min ((u.length : ℝ) / (k+1 : ℕ)) (changes u v : ℝ) := by
  rw [← edit_sum]
  exact hp.localized (edit_cycle _ _) k
    (fun i _ => by unfold event; split <;> norm_num) (fun _ hi => witness he hi)

omit [DecidableEq ι] in
theorem loggap_prod {n : ℕ} {x y : ℕ → ℂ} {a : ℕ → ℝ}
    (h : ∀ i < n, LogGap (x i) (y i) (a i)) :
    LogGap (∏ i ∈ range n, x i) (∏ i ∈ range n, y i) (∑ i ∈ range n, a i) := by
  induction n with
  | zero => simp only [range_zero, prod_empty, sum_empty]; exact LogGap.refl _
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    exact (ih (fun i hi => h _ (Nat.lt_succ_of_lt hi))).mul (h n (Nat.lt_succ_self n))

theorem observables (he : u.length = v.length) {a : ι → ℝ}
    (ha : ∀ b, 0 ≤ a b) (hs : ∀ b, a b ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    {f : List ι → ℂ} (hf : ∀ b : List ι, b.length = k+1 → LogGap (f b) 1 (C * toll a b)) :
    LogGap ((cyclic (k+1) u).map f).prod ((cyclic (k+1) v).map f).prod
      (2*C*min ((u.length : ℝ) / (k+1 : ℕ)) (changes u v : ℝ)) := by
  have hu := tape_cycle ha hs u
  have hv : Cycle u.length (tape a v) := he.symm ▸ tape_cycle ha hs v
  let cost := fun i => C * (charge (tape a u) i k * event u v (k+1) i +
    charge (tape a v) i k * event u v (k+1) i)
  rw [block_product, block_product, ← he]
  apply LogGap.mono (loggap_prod (a := cost) ?_)
  · unfold cost
    rw [← mul_sum, sum_add_distrib]
    rw [mul_comm 2, mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (edit_cost he hu k) (edit_cost he hv k)) hC
  · intro i hi
    unfold cost event
    by_cases hb : block u (k+1) i = block v (k+1) i
    · rw [if_pos hb, mul_zero, mul_zero, add_zero, mul_zero, hb]
      exact LogGap.refl _
    · have hi' : i < v.length := he ▸ hi
      have h1 := hf _ (block_length hi (k+1))
      have h2 := hf _ (block_length hi' (k+1))
      rw [toll_block a hi] at h1
      rw [toll_block a hi'] at h2
      rw [if_neg hb, mul_one, mul_one, mul_add]
      exact h1.trans h2.symm

end RealMultipliers.Discount
