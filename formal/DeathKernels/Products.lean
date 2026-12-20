import DeathKernels.Walk

/-! Countable stochastic products and commutation with a power. -/

noncomputable section
namespace DeathKernels

variable {P K L : Kernel}

def countMul (P K : Kernel) (i j : ℕ) : ℝ := ∑' k, P i k * K k j

theorem Stochastic.pair_summable (hp : Stochastic P) (hk : Stochastic K) (i : ℕ) :
    Summable (Function.uncurry fun j k => P i j * K j k) := by
  apply (summable_prod_of_nonneg (f := Function.uncurry fun j k => P i j * K j k)
    (fun jk => mul_nonneg
    (hp.nonneg i jk.1) (hk.nonneg jk.1 jk.2))).mpr
  constructor
  · intro j
    change Summable (fun k => P i j * K j k)
    exact (hk.mass j).summable.mul_left (P i j)
  · change Summable (fun j => ∑' k, P i j * K j k)
    simp only [tsum_mul_left, fun j => (hk.mass j).tsum_eq, mul_one]
    exact (hp.mass i).summable

theorem Stochastic.countMul (hp : Stochastic P) (hk : Stochastic K) :
    Stochastic (DeathKernels.countMul P K) := by
  constructor
  · exact fun i j => tsum_nonneg (fun k => mul_nonneg (hp.nonneg i k) (hk.nonneg k j))
  intro i
  have h := hp.pair_summable hk i
  have hs : Summable (DeathKernels.countMul P K i) := h.prod_symm.prod
  apply hs.hasSum_iff.mpr
  unfold DeathKernels.countMul
  rw [h.tsum_comm]
  simp only [tsum_mul_left, fun j => (hk.mass j).tsum_eq, mul_one, (hp.mass i).tsum_eq]

theorem countMul_assoc (hp : Stochastic P) (hk : Stochastic K) (hl : Stochastic L) :
    countMul (countMul P K) L = countMul P (countMul K L) := by
  funext i j
  have h : Summable (Function.uncurry fun k m => P i k * K k m * L m j) := by
    apply Summable.of_nonneg_of_le _ _ (hp.pair_summable hk i)
    · intro km
      exact mul_nonneg (mul_nonneg (hp.nonneg _ _) (hk.nonneg _ _)) (hl.nonneg _ _)
    · intro km
      exact mul_le_of_le_one_right (mul_nonneg (hp.nonneg _ _) (hk.nonneg _ _))
        (hl.bound km.2 j)
  unfold countMul
  simp only [← tsum_mul_right, ← tsum_mul_left, ← mul_assoc]
  exact h.tsum_comm

theorem Stochastic.walk (hp : Stochastic P) (n : ℕ) : Stochastic (DeathKernels.walk P n) := by
  induction n with
  | zero =>
    constructor
    · intro i j
      simp only [DeathKernels.walk]
      split
      · exact zero_le_one
      · exact le_rfl
    · intro i
      simp only [DeathKernels.walk]
      simpa only [eq_comm] using (hasSum_ite_eq i (1 : ℝ))
  | succ n ih => exact hp.countMul ih

theorem countMul_walk (hp : Stochastic P) (n : ℕ) :
    countMul (walk P n) P = countMul P (walk P n) := by
  induction n with
  | zero =>
    funext i j
    change countMul (walk P 0) P i j = walk P 1 i j
    rw [walk_one]
    unfold countMul
    rw [tsum_eq_single i]
    · simp [walk]
    · intro k hk
      simp [walk, Ne.symm hk]
  | succ n ih =>
    change countMul (countMul P (walk P n)) P = countMul P (countMul P (walk P n))
    rw [countMul_assoc hp (hp.walk n) hp, ih]

theorem commutes_root (hp : Stochastic P) {r : ℕ} (he : walk P r = K) :
    CommutesViaSums K P := by
  subst K
  exact fun i j => congrFun (congrFun (countMul_walk hp r) i) j

end DeathKernels
