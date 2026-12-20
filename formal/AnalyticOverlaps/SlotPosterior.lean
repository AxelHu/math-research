import AnalyticOverlaps.SlotPrefix

/-! Relative posterior loss. The estimate for a fixed true list is paid
for only when its coarse class actually contains two refined outcomes. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {A G C Y Z : Type*} {k : ℕ}
variable {b : A → Y} {c : A → C} {z : Sample A G k → Z}

lemma Collision.nontrivial {r : Row A k} {i : Fin k} {g : G}
    (h : Collision c b z r i g) : Ambiguous b c (r i) := by
  obtain ⟨s, hc, _, _, hb⟩ := h
  exact ⟨s i, hc i, hb⟩

variable [Fintype G] {q : G → ℝ} {ε : ℝ}

def prob (q : G → ℝ) (E : G → Prop) : ℝ :=
  ∑ g, q g * hit (E g)

lemma prob_nonneg (hq : ∀ g, 0 < q g) (E : G → Prop) : 0 ≤ prob q E :=
  sum_nonneg (fun g _ => mul_nonneg (hq g).le (hit_nonneg _))

lemma prob_on_active (r : Row A k) (i : Fin k) (he : prob q (Collision c b z r i) ≤ ε) :
    prob q (Collision c b z r i) ≤ ε * hit (Ambiguous b c (r i)) := by
  by_cases ha : Ambiguous b c (r i)
  · simpa only [hit, if_pos ha, mul_one] using he
  · have h (g : G) : ¬Collision c b z r i g := fun h => ha h.nontrivial
    simp [prob, hit, h, ha]

variable [Fintype A] {p : A → ℝ} {M μ₀ d : ℝ}

/-- This holds for every fixed true row. Only the guard is averaged. -/
lemma relative_price (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (hmin : ∀ a, μ₀ ≤ p a) (hμ : 0 < μ₀)
    (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hd : log M ≤ d)
    (r : Row A k) (i : Fin k) (he : prob q (Collision c b z r i) ≤ ε) :
    (1 - d * ε / μ₀) * surprise p b c (r i) ≤
      ∑ g, q g * credit p b c z M i (r,g) := by
  have hprob : prob q (Collision c b z r i) ≤ ε * surprise p b c (r i) / μ₀ := by
    apply (le_div_iff₀ hμ).mpr
    refine (mul_le_mul_of_nonneg_right (prob_on_active r i he) hμ.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ambiguity_price hp hp1 hmin b c (r i)) hε
  have hcost : prob q (Collision c b z r i) * log M ≤
      (ε * surprise p b c (r i) / μ₀) * d :=
    mul_le_mul hprob hd (log_nonneg hM) ((prob_nonneg hq _).trans hprob)
  have hid : (∑ g, q g * credit p b c z M i (r,g)) =
      surprise p b c (r i) - prob q (Collision c b z r i) * log M := by
    simp only [credit, prob, mul_sub, sum_sub_distrib, ← mul_assoc,
      ← sum_mul, hq1, one_mul]
  rw [hid]
  simp only [div_eq_mul_inv] at hcost ⊢
  linarith only [hcost]

lemma slot_credit (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (hmin : ∀ a, μ₀ ≤ p a) (hμ : 0 < μ₀)
    (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hd : log M ≤ d)
    (he : ∀ r i, prob q (Collision c b z r i) ≤ ε) (i : Fin k) :
    (1 - d * ε / μ₀) * (∑ a, p a * surprise p b c a) ≤
      ∑ x, law p q k x * credit p b c z M i x := by
  rw [← wordLaw_marginal hp1 i (surprise p b c), mul_sum, Fintype.sum_prod_type]
  refine sum_le_sum fun r _ => ?_
  rw [mul_left_comm]
  simp only [law, mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (relative_price hp hp1 hmin hμ hq hq1 hε hM hd r i (he r i)) (wordLaw_pos hp k r).le

/-- Row entropy conditioned on the complete public report, in bits. The
guard law need not be uniform. The result allows many target words for
one true fine label, even if they induce different observations. -/
theorem entropy_of_collisions (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (hmin : ∀ a, μ₀ ≤ p a) (hμ : 0 < μ₀)
    (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hcard : (Fintype.card A : ℝ) ≤ M)
    (hd : log M ≤ d) (he : ∀ r i, prob q (Collision c b z r i) ≤ ε) :
    (1 - d * ε / μ₀) * k * entropy p b c ≤
      entropy (law p q k) z (report c) := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have h := (sum_le_sum fun (i : Fin k) _ =>
    slot_credit hp hp1 hmin hμ hq hq1 hε hM hd he i).trans
    (total_credit hp hq hpos hcard b c z)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [entropy, entropy, ← mul_div_assoc, mul_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right h (log_nonneg (by norm_num))

end AnalyticOverlaps.Slot
