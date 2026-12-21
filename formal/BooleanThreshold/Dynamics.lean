import BooleanThreshold.BinaryLaw

/-! Subset tests for actual probability laws and the conditional formula
for a mixed disjointness mass. -/

noncomputable section
namespace BooleanThreshold

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ ν : Weights ι} {p : ℝ} {A B : Finset ι}

theorem loss_row (μ ν : Weights ι) (p : ℝ) (A : Finset ι) :
    loss μ ν A = ∑ X, μ X * active A X * (excess ν p A - excess ν p (A ∩ X)) := by
  apply Finset.sum_congr rfl
  intro X _
  have e : excess ν p A - excess ν p (A ∩ X) =
      expect ν (hit A) - expect ν (hit (A ∩ X)) := by
    unfold excess
    ring
  rw [e, expect, expect, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [gap_trace]
  ring

theorem Probability.next_excess (h : Probability μ) (p : ℝ) (A : Finset ι) :
    excess (BooleanThreshold.update μ) p A = advance μ p A := by
  have hx : tensor μ μ (fun X _ => hit A X) = expect μ (hit A) := by
    unfold tensor expect
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, h.mass, mul_one]
  have hy : tensor μ μ (fun _ Y => hit A Y) = expect μ (hit A) := by
    unfold tensor expect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, h.mass, one_mul]
  have e : expect (BooleanThreshold.update μ) (hit A) * 2 + loss μ μ A =
      tensor μ μ (fun X _ => hit A X) + tensor μ μ (fun _ Y => hit A Y) := by
    rw [update_expect]
    unfold loss tensor
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    unfold gap
    ring
  rw [hx, hy] at e
  unfold advance excess
  linarith only [e]

theorem excess_mono (hμ : ∀ X, 0 ≤ μ X) (p : ℝ) (h : A ⊆ B) :
    excess μ p A ≤ excess μ p B := by
  unfold excess
  exact sub_le_sub (Finset.sum_le_sum fun X _ =>
    mul_le_mul_of_nonneg_left (hit_mono h X) (hμ X)) le_rfl

theorem hit_le_one (h : Probability μ) (A : Finset ι) : expect μ (hit A) ≤ 1 := by
  conv_rhs => rw [← h.mass]
  refine Finset.sum_le_sum fun X _ => mul_le_of_le_one_right (h.nonneg X) ?_
  unfold hit
  split <;> norm_num

theorem partial_le_hit (hμ : ∀ X, 0 ≤ μ X) (A : Finset ι) :
    partialMass μ A ≤ expect μ (hit A) :=
  Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (active_bounds A X).2 (hμ X)

theorem Probability.partial_le_one (h : Probability μ) (A : Finset ι) :
    partialMass μ A ≤ 1 :=
  (partial_le_hit h.nonneg A).trans (hit_le_one h A)

theorem loss_singleton (μ ν : Weights ι) (i : ι) : loss μ ν {i} = 0 := by
  rw [loss_row μ ν 0]
  refine Finset.sum_eq_zero fun X _ => ?_
  rcases Finset.subset_singleton_iff.mp
    (show ({i} : Finset ι) ∩ X ⊆ {i} from inter_subset_left) with h|h
  · simp [active, h]
  · simp [h]

theorem Marginals.zero_singleton (h : Marginals μ p) (i : ι) :
    excess μ p {i} = 0 := by
  rw [excess, h.singleton, sub_self]

theorem Marginals.update (h : Marginals μ p) :
    Marginals (BooleanThreshold.update μ) p := by
  refine ⟨h.toProbability.update, fun i => ?_⟩
  apply sub_eq_zero.mp
  exact (h.toProbability.next_excess p {i}).trans (by
    simp only [advance, loss_singleton, h.zero_singleton, zero_div, sub_zero])

theorem Marginals.iterate (h : Marginals μ p) (n : ℕ) : Marginals (orbit μ n) p := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.update

theorem Marginals.step (h : Marginals μ p) (n : ℕ) (A : Finset ι) :
    excess (orbit μ (n+1)) p A = advance (orbit μ n) p A :=
  (h.iterate n).toProbability.next_excess p A

theorem Marginals.nonnegative (h : Marginals μ p) (ha : A.Nonempty) :
    0 ≤ excess μ p A := by
  obtain ⟨i, hi⟩ := ha
  rw [← h.zero_singleton i]
  exact excess_mono h.nonneg p (singleton_subset_iff.mpr hi)

theorem Marginals.antitone (h : Marginals μ p) (A : Finset ι) :
    Antitone (fun n => excess (orbit μ n) p A) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [h.step, advance]
  exact sub_le_self _ (div_nonneg
    (loss_nonneg (h.iterate n).nonneg (h.iterate n).nonneg A) (by norm_num))

end BooleanThreshold
