import RankTwoDynamics.Multiple
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Scalar evolution for a persistent set of equally largest atoms.
The dimensionless amount of remaining mass, divided by one leading
atom, drops by at least a fixed fraction of that remaining mass. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology

structure Evolution (m η : ℝ) (a r p : ℕ → ℝ) : Prop where
  number : 1 ≤ m
  gap : 0 < η
  positive : ∀ n, 0 < a n
  capacity : ∀ n, m*a n ≤ r n
  bound : ∀ n, r n ≤ 1
  atom : ∀ n, a (n+1) = a n * (1 - r n + a n)
  total : ∀ n, r (n+1) = r n - p n
  diagonal : ∀ n, 0 ≤ r n^2 - m*a n^2 - p n ∧
    r n^2 - m*a n^2 - p n ≤ min ((1-η)*a n) (r n-m*a n) * (r n-m*a n)

def relative (m : ℝ) (a r : ℕ → ℝ) (n : ℕ) := (r n - m*a n) / a n

namespace Evolution

variable {m η : ℝ} {a r p : ℕ → ℝ} (E : Evolution m η a r p)

include E

theorem atom_le (n : ℕ) : a n ≤ r n :=
  (le_mul_of_one_le_left (E.positive n).le E.number).trans (E.capacity n)

theorem multiplier (n : ℕ) : 0 < 1-r n+a n ∧ 1-r n+a n ≤ 1 :=
  ⟨add_pos_of_nonneg_of_pos (sub_nonneg.mpr (E.bound n)) (E.positive n),
    by linarith only [E.atom_le n]⟩

theorem decreasing : Antitone a := by
  apply antitone_nat_of_succ_le
  intro n
  rw [E.atom n]
  exact mul_le_of_le_one_right (E.positive n).le (E.multiplier n).2

theorem rel_nonneg (n : ℕ) : 0 ≤ relative m a r n :=
  div_nonneg (sub_nonneg.mpr (E.capacity n)) (E.positive n).le

theorem rel_product (n : ℕ) : relative m a r n * a n = r n - m*a n :=
  div_mul_cancel₀ _ (E.positive n).ne'

theorem rel_total (n : ℕ) : r n = (m + relative m a r n) * a n := by
  linarith only [E.rel_product n]

theorem rel_loss (n : ℕ) :
    η * (r n - m*a n) ≤ (relative m a r n - relative m a r (n+1)) * (1-r n+a n) := by
  have hq := E.rel_product (n+1)
  rw [E.atom n, E.total n] at hq
  have hb := (E.diagonal n).2.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (E.capacity n)))
  apply le_of_mul_le_mul_right _ (E.positive n)
  have he := congrArg (fun x => x * (1-r n+a n)) (E.rel_product n)
  linarith only [he, hq, hb]

theorem rel_decreasing : Antitone (relative m a r) := by
  apply antitone_nat_of_succ_le
  intro n
  have hh := (mul_nonneg E.gap.le
    (sub_nonneg.mpr (E.capacity n))).trans (E.rel_loss n)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (E.multiplier n).1)

theorem rel_drop (n : ℕ) :
    η * (relative m a r n * a n) ≤ relative m a r n - relative m a r (n+1) := by
  rw [E.rel_product n]
  exact (E.rel_loss n).trans (mul_le_of_le_one_right
    (sub_nonneg.mpr (E.rel_decreasing (Nat.le_succ n))) (E.multiplier n).2)

theorem rel_limit : ∃ q : ℝ, 0 ≤ q ∧ Tendsto (relative m a r) atTop (𝓝 q) := by
  have hb : BddBelow (Set.range (relative m a r)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact E.rel_nonneg n
  have ht := tendsto_atTop_ciInf E.rel_decreasing hb
  exact ⟨_, ge_of_tendsto' ht E.rel_nonneg, ht⟩

theorem atom_limit : ∃ A : ℝ, 0 ≤ A ∧ Tendsto a atTop (𝓝 A) := by
  have hb : BddBelow (Set.range a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (E.positive n).le
  have ht := tendsto_atTop_ciInf E.decreasing hb
  exact ⟨_, ge_of_tendsto' ht (fun n => (E.positive n).le), ht⟩

end Evolution

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)
  {S : Finset X} {a η : ℝ}

def leading (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => leading a n * (1-internal D (op.iterate μ n)+leading a n)

theorem leaders_iterate (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (n : ℕ) :
    Leaders (op.iterate μ n) D S (leading μ D op a n) η := by
  induction n with
  | zero => exact hl
  | succ n ih =>
    rw [op.iterate_succ, leading]
    exact leader_step _ D op hd h ih

theorem leader_evolution (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) :
    Evolution S.card η (leading μ D op a) (fun n => internal D (op.iterate μ n))
      (op.crossingProbability μ) := by
  have hh := leaders_iterate μ D op hd h hl
  refine ⟨?_, hl.gap, fun n => (hh n).pos, fun n => leader_capacity _ D op hd (hh n),
    fun n => internal_le D _, fun _ => rfl, ?_, fun n => leader_diagonal _ D op hd h (hh n)⟩
  · exact_mod_cast (Finset.card_pos.mpr hl.populated)
  intro n
  rw [op.iterate_succ]
  exact internal_step _ D op hd h

end LinearRate.RankTwo
