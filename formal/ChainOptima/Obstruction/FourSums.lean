import ChainOptima.Obstruction.FourWeights

/-! Exact weights of the universal branch, all its competitors,
and a bound on the entire mass of a nonnegative law. -/

noncomputable section
namespace ChainOptima.Obstruction.Four

open Node

variable {a b c d : ℝ}

theorem prefix_next (a b c d : ℝ) (n : ℕ) :
    (∑ x ∈ prefixSet (n+1), w a b c d x) = a+d*(1-r n) := by
  rw [prefixSet,Finset.sum_insert (by simp),spineSet,
    Finset.sum_image (by intro x _ y _ h; exact Node.spine.inj h),
    Finset.sum_range_succ']
  simp only [w,add_zero,← Finset.mul_sum,r_sum]

theorem universal (a b c d : ℝ) :
    (∑ x ∈ branch 0, w a b c d x) = a+d+c := by
  rw [branch,Finset.sum_insert (by simp [prefixSet])]
  simp [prefixSet,spineSet,w]
  ring

theorem terminal (a b c d : ℝ) (n : ℕ) :
    (∑ x ∈ branch (n+1), w a b c d x) = a+d+c - probe d b c n := by
  rw [branch,Finset.sum_insert (by simp [prefixSet]),prefix_next,w,probe]
  ring

theorem Good.prefix_cap (h : Good a b c d) (n : ℕ) :
    (∑ x ∈ prefixSet n, w a b c d x) ≤ a+d := by
  cases n with
  | zero => simpa [prefixSet,spineSet,w] using h.d0
  | succ n =>
    rw [prefix_next]
    exact add_le_add le_rfl (mul_le_of_le_one_right h.d0 (sub_le_self _ (r_pos n).le))

theorem probe_cap (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : probe a b c n ≤ a+c := by
  have hh := mul_le_mul_of_nonneg_left (r_lt n).le (mul_nonneg ha (r_pos n).le)
  have hu := mul_le_of_le_one_right ha (r_lt n).le
  unfold probe
  linarith only [hh,hu,mul_nonneg hb (r_pos n).le]

theorem Good.test_cap (h : Good a b c d) (n : ℕ) :
    w a b c d (test n) ≤ ((a+d+c)/4)*r n := by
  cases n with
  | zero =>
    rw [w,show r 0 = 1/2 by norm_num [r]]
    linarith only [h.a0,h.d0,h.b_bound]
  | succ n =>
    rw [w]
    have hh : (if n % 2 = 0 then probe d b c (n/2) else probe a d c (n/2)) ≤
        2*(a+d+c) := by
      split
      · exact (probe_cap h.d0 h.b0 _).trans (by linarith only [h.a0,h.d0,h.c0])
      · exact (probe_cap h.a0 h.d0 _).trans (by linarith only [h.a0,h.d0,h.c0])
    apply (mul_le_mul_of_nonneg_left hh (div_nonneg (r_pos _).le (by norm_num))).trans_eq
    ring

theorem Good.H0 (h : Good a b c d) : 0 ≤ a+d+c := add_nonneg (add_nonneg h.a0 h.d0) h.c0

theorem Good.test_small (h : Good a b c d) (n : ℕ) :
    w a b c d (test n) ≤ (a+d+c)/8 := by
  exact (h.test_cap _).trans ((mul_le_mul_of_nonneg_left (r_half n)
    (div_nonneg h.H0 (by norm_num))).trans_eq (by ring))

theorem Good.leaf_cap (h : Good a b c d) (n : ℕ) :
    w a b c d (leaf n) ≤ (2*(d+c)+4*b)*r n := by
  cases n with
  | zero =>
    rw [w,show r 0 = 1/2 by norm_num [r]]
    linarith only [h.b0]
  | succ n =>
    rw [w,r_succ]
    linarith only [mul_nonneg h.d0 (sq_nonneg (r n)),mul_nonneg h.c0 (r_pos n).le]

theorem Good.cover_cap (h : Good a b c d) (n : ℕ) :
    (∑ x ∈ cover n, w a b c d x) ≤ a+d+(2*(d+c)+4*b)+(a+d+c)/4 := by
  let E := (Finset.range (n+1)).image leaf
  let Z := (Finset.range (n+1)).image test
  have he : Disjoint (prefixSet n) E := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    simp [prefixSet] at hx
  have hz : Disjoint (prefixSet n ∪ E) Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    simp [prefixSet,E] at hx
  have hu (f : ℕ → Node) (hi : Function.Injective f) (A : ℝ)
      (ha : 0 ≤ A) (hh : ∀ i, w a b c d (f i) ≤ A * r i) :
      (∑ x ∈ (Finset.range (n+1)).image f, w a b c d x) ≤ A := by
    rw [Finset.sum_image hi.injOn]
    apply (Finset.sum_le_sum (fun i _ => hh i)).trans
    rw [← Finset.mul_sum,r_sum]
    exact mul_le_of_le_one_right ha (sub_le_self _ (r_pos n).le)
  have h1 := hu leaf (fun _ _ h => Node.leaf.inj h) (2*(d+c)+4*b)
    (by linarith only [h.d0,h.c0,h.b0]) h.leaf_cap
  have h2 := hu test (fun _ _ h => Node.test.inj h) ((a+d+c)/4)
    (div_nonneg h.H0 (by norm_num)) h.test_cap
  rw [cover,Finset.sum_union hz,Finset.sum_union he]
  exact add_le_add (add_le_add (h.prefix_cap _) h1) h2

end ChainOptima.Obstruction.Four
