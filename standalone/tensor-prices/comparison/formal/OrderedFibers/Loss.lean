module

public import OrderedFibers.Compress
public import OrderedFibers.Slope

@[expose] public section

/-!
# Summing the compressed and the ordinary losses

A strictly positive joint value forces every compressed mass, and
therefore every individual optimum, to be strictly positive. No
lower bound on the optimum itself is assumed.
-/

noncomputable section
namespace OrderedPhases.Power.Fibers

variable {I : Type} [Fintype I]

theorem coordinate_pos {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hp : 0 < ∏ i, s i) (i : I) :
    0 < s i := by
  refine lt_of_le_of_ne (hs i) (fun he => ?_)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) he.symm] at hp
  exact lt_irrefl _ hp

theorem loss_transfer {v s : I → ℝ} {N B C : ℝ}
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1)
    (hvs : ∀ i, v i ≤ s i) (hv : ∀ i, 0 ≤ v i)
    (hn : ∀ i, s i ≤ N*v i) (hp : 0 < B) (hb : B ≤ ∏ i, s i)
    (hg : ∑ i, (1-v i) ≤ C * loss B) :
    0 < ∏ i, v i ∧ loss (∏ i, v i) ≤ (1 + slope N * C) * loss B := by
  have hsp := coordinate_pos hs (hp.trans_le hb)
  have hvp (i : I) : 0 < v i := by
    refine lt_of_le_of_ne (hv i) (fun he => ?_)
    have h := (hsp i).trans_le (hn i)
    rw [← he, mul_zero] at h
    exact lt_irrefl _ h
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => comparison (hvp i) (hvs i) (hu i) (hn i))
  rw [← loss_prod hvp, Finset.sum_add_distrib, ← Finset.mul_sum, ← loss_prod hsp] at he
  have hs' : loss (∏ i, s i) ≤ loss B := neg_le_neg (Real.log_le_log hp hb)
  refine ⟨Finset.prod_pos (fun i _ => hvp i), he.trans ?_⟩
  rw [add_mul, one_mul, mul_assoc]
  exact add_le_add hs' (mul_le_mul_of_nonneg_left hg (slope_nonneg _))

variable {X J D : Type} [Fintype X] [Fintype J] [DecidableEq I]
  (L : J → X → D) (μ : I → Law X) (q : I → X → Circle)
  (V : X → Word X) (T : X → ℕ) (τ : ℝ)

def totalCost := ∑ x, cost τ (V x) (T x)

omit [Fintype J] in
theorem cost_nonnegative (ht : 0 < τ) : 0 ≤ totalCost V T τ :=
  Finset.sum_nonneg (fun _ _ => cost_nonneg ht _ _)

theorem gap_sum (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) (hv : Repairs L V)
    (hg : ∀ x, Glues L (V x) (T x)) (hb : 0 < joint L μ q) :
    ∑ i, (1-value L (μ i) (q i)) ≤ totalCost V T τ * loss (joint L μ q) := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => gap L (μ i) (q i) hv)
  have h₂ := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => one_word L μ q (hg x) ht hm hb)
  rw [Finset.sum_comm] at h₁
  rw [← Finset.sum_mul] at h₂
  exact h₁.trans h₂

variable [DecidableEq J] [Fintype D] [DecidableEq D]

theorem joint_loss (N : ℝ) (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x)
    (hv : Repairs L V) (hg : ∀ x, Glues L (V x) (T x))
    (hr : ∀ i, mass L (μ i) (q i) ≤ N * value L (μ i) (q i))
    (hb : 0 < joint L μ q) :
    0 < ∏ i, value L (μ i) (q i) ∧
    loss (∏ i, value L (μ i) (q i)) ≤
      (1 + slope N * totalCost V T τ) * loss (joint L μ q) :=
  loss_transfer (fun i => nonneg L (μ i) (q i)) (fun _ => le_one _ _ _)
    (fun i => value_le_mass L (μ i) (q i)) (fun _ => value_nonneg _ _ _)
    hr hb (joint_upper L μ q) (gap_sum L μ q V T τ ht hm hv hg hb)

end OrderedPhases.Power.Fibers
