import AnalyticOverlaps.SlotGeometric

/-! Uniform multiplicative entropy recovery after a first return estimate.
The relative loss depends on the word length but not the number of slots. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real Filter
open scoped Classical Topology

variable {A G C Y Z : Type*} {k n : ℕ} {d M μ₀ : ℝ}
variable [Fintype A] [Fintype G]
variable {p : A → ℝ} {q : G → ℝ}
variable {b : A → Y} {c : A → C} {z : Sample A G k → Z} {T : Returns A G k}

def relativeLoss (M : ℝ) (n : ℕ) : ℝ :=
  n * bitLog M / 4^n

lemma relativeLoss_tendsto (M : ℝ) :
    Tendsto (relativeLoss M) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) / 4^n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2/4) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => by dsimp; positivity) ?_
    intro n
    dsimp only
    rw [div_pow]
    have hle : (n : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    exact div_le_div_of_nonneg_right hle (by positivity)
  have he : relativeLoss M = (fun n : ℕ => (n : ℝ) / 4^n * bitLog M) := by
    funext n
    unfold relativeLoss
    ring
  rw [he]
  simpa using h0.mul_const (bitLog M)

/-- Collision probability for every true row, at every prescribed index.
Only a single fixed pair of shorter lists enters the probabilistic input. -/
theorem collision_small (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hμ : 0 < μ₀) (hμ1 : μ₀ ≤ 1)
    (hd : 2 * bitLog M + bitLog (1/μ₀) + 4 ≤ d)
    (hcard : (Fintype.card A : ℝ) ≤ M^n) (hq : ∀ g, 0 < q g)
    (he : Endpoints T b c z) (hf : FirstBound T q c (returnCost d n))
    (r : Row A k) (i : Fin k) :
    prob q (Collision c b z r i) ≤ (μ₀/4)^n :=
  (collision_cost hq he hf hcard (fun L => (returnCost_pos d n L).le) r i).trans
    (all_windows hn hM hμ hμ1 hd _)

/-- The finite row inequality also allows the targets to be distinct
maps with their accumulated masses. -/
theorem entropy_of_first_return (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hμ : 0 < μ₀) (hμ1 : μ₀ ≤ 1)
    (hd : 2 * bitLog M + bitLog (1/μ₀) + 4 ≤ d)
    (hcard : (Fintype.card A : ℝ) ≤ M^n)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (hmin : ∀ a, μ₀^n ≤ p a)
    (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1)
    (he : Endpoints T b c z) (hf : FirstBound T q c (returnCost d n)) :
    (1 - relativeLoss M n) * k * entropy p b c ≤
      entropy (law p q k) z (report c) := by
  have hprice : log (M^n) ≤ n * bitLog M := by
    rw [log_pow]
    exact mul_le_mul_of_nonneg_left (log_le_bitLog hM) (Nat.cast_nonneg _)
  have h := entropy_of_collisions hp hp1 hmin (pow_pos hμ n) hq hq1
    (pow_nonneg (by positivity : 0 ≤ μ₀/4) n) (one_le_pow₀ hM) hcard hprice
    (collision_small hn hM hμ hμ1 hd hcard hq he hf)
  have heq : n * bitLog M * (μ₀/4)^n / μ₀^n = relativeLoss M n := by
    rw [relativeLoss, div_pow]
    field_simp
  rwa [heq] at h

variable {Λ : Type*} [Fintype Λ] [Nonempty Λ]

def leastMass (w : Λ → ℝ) := univ.inf' univ_nonempty w

lemma leastMass_pos {w : Λ → ℝ} (hw : ∀ a, 0 < w a) : 0 < leastMass w :=
  (lt_inf'_iff _).mpr (fun a _ => hw a)

lemma leastMass_le (w : Λ → ℝ) (a : Λ) : leastMass w ≤ w a :=
  inf'_le w (mem_univ a)

lemma leastMass_le_one {w : Λ → ℝ} (hw : ∀ a, 0 < w a) (h1 : ∑ a, w a = 1) :
    leastMass w ≤ 1 := by
  obtain ⟨a⟩ : Nonempty Λ := inferInstance
  exact (leastMass_le w a).trans
    ((single_le_sum (f := w) (fun i _ => (hw i).le) (mem_univ a)).trans_eq h1)

lemma alphabet_one (Λ : Type*) [Fintype Λ] [Nonempty Λ] :
    (1 : ℝ) ≤ Fintype.card Λ := by
  exact_mod_cast (Fintype.card_pos (α := Λ))

/-- Specialization to actual words. The cardinality and the minimum
probability bounds are proved for every finite alphabet. -/
theorem entropy_words {w : Λ → ℝ} (hw : ∀ a, 0 < w a) (hw1 : ∑ a, w a = 1)
    (hn : 1 ≤ n)
    (hd : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass w) + 4 ≤ d)
    (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1)
    {b : Row Λ n → Y} {c : Row Λ n → C} {z : Sample (Row Λ n) G k → Z}
    {T : Returns (Row Λ n) G k}
    (he : Endpoints T b c z) (hf : FirstBound T q c (returnCost d n)) :
    (1 - relativeLoss (Fintype.card Λ) n) * k * entropy (wordLaw w n) b c ≤
      entropy (law (wordLaw w n) q k) z (report c) := by
  have hμ := leastMass_pos hw
  have hcard : (Fintype.card (Row Λ n) : ℝ) ≤ (Fintype.card Λ : ℝ)^n := by
    simp [Row]
  exact entropy_of_first_return hn (alphabet_one Λ) hμ (leastMass_le_one hw hw1)
    hd hcard (wordLaw_pos hw n) (wordLaw_total hw1 n)
    (wordLaw_min hμ.le (leastMass_le w) n) hq hq1 he hf

end AnalyticOverlaps.Slot
