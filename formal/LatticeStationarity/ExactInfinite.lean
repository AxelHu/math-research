import LatticeStationarity.Archimedean

/-! Geometric sums in both directions leave a length factor precisely
at infinite places with unit modulus. -/

noncomputable section

namespace LatticeStationarity

open NumberField Finset

variable {K : Type*} [Field K] {β z : K} {n g : ℕ} {S : Finset K}

def loss (S : Finset K) (β : K) (v : InfinitePlace K) :=
  if 1 < v β then placeBound S β⁻¹ v else placeBound S β v

theorem loss_one (S : Finset K) (β : K) (v : InfinitePlace K) : 1 ≤ loss S β v := by
  unfold loss
  split <;> exact placeBound_one _ _ _

def neutral (β : K) (v : InfinitePlace K) := if v β = 1 then v.mult else 0

theorem Cancellation.expanding (h : Cancellation S β n g z)
    (v : InfinitePlace K) (hv : 1 < v β) : v z ≤ placeBound S β⁻¹ v := by
  have ht : v β⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hv
  obtain ⟨a,ha,he⟩ := h.left
  rw [he,placeBound,if_pos ht]
  exact geometric_bound v.1 ht (zero_le_one.trans (digitBound_one _ _))
    (fun i hi => digit_le v (ha i hi))

theorem Cancellation.local_bound (h : Cancellation S β n g z) (v : InfinitePlace K) :
    v z ^ v.mult ≤ (min (v β) 1 ^ v.mult) ^ g *
      (((n : ℝ)+1) ^ neutral β v * loss S β v ^ v.mult) := by
  rcases lt_trichotomy (v β) 1 with hv|hv|hv
  · rw [min_eq_left hv.le,neutral,if_neg hv.ne,pow_zero,one_mul,
      loss,if_neg hv.not_gt,← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (v.1.nonneg _) (h.decay v hv) _
  · rw [min_eq_right hv.ge,one_pow,one_pow,one_mul,neutral,if_pos hv,
      loss,if_neg hv.not_gt,← mul_pow]
    exact pow_le_pow_left₀ (v.1.nonneg _) (h.infinite v) _
  · rw [min_eq_right hv.le,one_pow,one_pow,one_mul,neutral,if_neg hv.ne',
      pow_zero,one_mul,loss,if_pos hv]
    exact pow_le_pow_left₀ (v.1.nonneg _) (h.expanding v hv) _

variable [NumberField K]

def infiniteFactor (β : K) : ℝ :=
  ∏ v : InfinitePlace K, min (v β) 1 ^ v.mult

def neutralDegree (β : K) : ℕ :=
  ∑ v : InfinitePlace K, neutral β v

def digitLoss (S : Finset K) (β : K) : ℝ :=
  ∏ v : InfinitePlace K, loss S β v ^ v.mult

theorem digitLoss_one (S : Finset K) (β : K) : 1 ≤ digitLoss S β :=
  one_le_prod fun _ _ => one_le_pow₀ (loss_one _ _ _)

theorem infinite_pos (hb : β ≠ 0) : 0 < infiniteFactor β :=
  prod_pos fun _ _ => pow_pos (lt_min (InfinitePlace.pos_iff.mpr hb) zero_lt_one) _

theorem infinite_lt_one (w : InfinitePlace K) (hw : w β < 1) : infiniteFactor β < 1 := by
  classical
  let f (v : InfinitePlace K) := min (v β) 1 ^ v.mult
  have he : infiniteFactor β = f w * ∏ v ∈ univ.erase w, f v :=
    (mul_prod_erase _ _ (mem_univ w)).symm
  rw [he]
  have hw0 : 0 ≤ f w := pow_nonneg (le_min (w.1.nonneg _) zero_le_one) _
  have hl : f w < 1 := by
    rw [show f w = w β ^ w.mult by simp [f, min_eq_left hw.le]]
    exact pow_lt_one₀ (w.1.nonneg _) hw InfinitePlace.mult_pos.ne'
  apply lt_of_le_of_lt _ hl
  apply mul_le_of_le_one_right hw0
  exact prod_le_one (fun v _ => pow_nonneg (le_min (v.1.nonneg _) zero_le_one) _)
    (fun v _ => pow_le_one₀ (le_min (v.1.nonneg _) zero_le_one) (min_le_right _ _))

theorem Cancellation.infinite_sharp (h : Cancellation S β n g z) :
    (∏ v : InfinitePlace K, v z ^ v.mult) ≤
      infiniteFactor β ^ g * (((n : ℝ)+1) ^ neutralDegree β * digitLoss S β) := by
  have hb := prod_le_prod (s := univ) (fun v _ => pow_nonneg (v.1.nonneg _) _)
    (fun v _ => h.local_bound v)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_pow_eq_pow_sum] at hb
  exact hb

end LatticeStationarity
