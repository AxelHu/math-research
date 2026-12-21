import KleinCorrelations.Minimum
import KleinCorrelations.Words

/-!
# The commuting observable game

Work over a real inner product space. In particular a complex Hilbert
strategy can be read using the real part of its inner product. A player
has a single family of self-adjoint involutions on this common space.
We use an integer target exponent, representing the sign (-1)^b.
-/

noncomputable section

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace KleinCorrelations

variable {X J Q E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local hypotheses on a commuting-operator strategy. -/
structure Strategy (J Q E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  A : J → Q → Module.End ℝ E
  invol : ∀ j s, A j s * A j s = 1
  symm : ∀ j s, (A j s).IsSymmetric
  cross : ∀ i j, i ≠ j → ∀ s t, Commute (A i s) (A j t)
  state : E
  unit : ‖state‖ = 1

lemma Preserves.prod {M : List (Module.End ℝ E)} (h : ∀ A ∈ M, Preserves A) :
    Preserves M.prod := by
  induction M with
  | nil => exact fun _ _ => rfl
  | cons A M ih =>
    intro u v
    rw [List.prod_cons, Module.End.mul_apply, Module.End.mul_apply, h A (by simp)]
    exact ih (fun B hb => h B (List.mem_cons_of_mem A hb)) u v

lemma Preserves.sign {A : Module.End ℝ E} (h : Preserves A) (b : ℤ) :
    Preserves (((-1 : ℝ) ^ b) • A) := by
  intro u v
  rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
    real_inner_smul_right, h, neg_one_zpow_eq_ite]
  split <;> ring

lemma Strategy.local_preserves (S : Strategy J Q E) (j : J) (s : Q) :
    Preserves (S.A j s) := by
  intro u v
  rw [S.symm j s, ← Module.End.mul_apply, S.invol, Module.End.one_apply]

variable [Fintype J]

def signed (L : J → X → Q) (b : X → ℤ) (S : Strategy J Q E) (x : X) : Module.End ℝ E :=
  ((-1 : ℝ) ^ b x) • joint L S.A Finset.univ.toList x

lemma signed_preserves (L : J → X → Q) (b : X → ℤ) (S : Strategy J Q E) (x : X) :
    Preserves (signed L b S x) := by
  apply Preserves.sign
  apply Preserves.prod
  intro A hA
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
  exact S.local_preserves _ _

private lemma scalar_product (U : X → Module.End ℝ E) (b : X → ℤ) (w : List X) :
    (w.map (fun x => ((-1 : ℝ) ^ b x) • U x)).prod =
      ((-1 : ℝ) ^ (w.map b).sum) • (w.map U).prod := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

theorem signed_product (L : J → X → Q) (b : X → ℤ) (S : Strategy J Q E)
    (w : List X) (hw : ∀ j, Erases (w.map (L j))) (hodd : Odd (w.map b).sum) :
    (w.map (signed L b S)).prod = -1 := by
  unfold signed
  rw [scalar_product, word_identity L S.A S.invol S.cross _ (Finset.nodup_toList _) w hw,
    hodd.neg_one_zpow, neg_one_smul]

variable [Fintype X]

/-- Expected loss, with the target sign absorbed into each joint observable. -/
def gameLoss (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ) (S : Strategy J Q E) : ℝ :=
  opLoss μ (signed L b S) S.state

variable [DecidableEq X]

/-- Any cancelling word of odd target parity gives a lower bound
using its actual unsigned multiplicities, including extra occurrences. -/
theorem game_lower (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (S : Strategy J Q E) (w : List X) (hw : ∀ j, Erases (w.map (L j)))
    (hodd : Odd (w.map b).sum) :
    ∃ d ∈ admissible (fun x => w.count x), cost μ d ≤ gameLoss L b μ S := by
  apply angular_lower μ hμ (signed L b S) (signed_preserves L b S) S.state S.unit w _ _
    (fun _ => rfl)
  rw [signed_product L b S w hw hodd]
  simp

/-- Only these two properties of an exact ordered lift are needed. -/
structure ExactWord (L : J → X → Q) (r : X → ℤ) (w : List X) : Prop where
  erases : ∀ j, Erases (w.map (L j))
  counts : ∀ x, w.count x = (r x).natAbs

omit [Fintype J] in
lemma ExactWord.odd {L : J → X → Q} {r : X → ℤ} {w : List X} (h : ExactWord L r w)
    (b : X → ℤ) (hb : Odd (∑ x, r x * b x)) : Odd (w.map b).sum := by
  have he : Even (∑ x, (|(r x)| - r x) * b x) := by
    apply Finset.even_sum
    intro x _
    apply Even.mul_right
    rcases le_total 0 (r x) with hx | hx
    · simp [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      exact ⟨-r x, by ring⟩
  rw [← sum_count]
  simp_rw [h.counts, Int.natCast_natAbs]
  convert hb.add_even he using 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exact_lower (L : J → X → Q) (b r : X → ℤ) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (S : Strategy J Q E) (w : List X) (hw : ExactWord L r w)
    (hb : Odd (∑ x, r x * b x)) :
    ∃ d ∈ admissible (fun x => (r x).natAbs), cost μ d ≤ gameLoss L b μ S := by
  simpa only [hw.counts] using game_lower L b μ hμ S w hw.erases (hw.odd b hb)

end KleinCorrelations
