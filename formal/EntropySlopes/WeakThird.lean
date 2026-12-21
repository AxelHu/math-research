import EntropySlopes.GroupCount
import Mathlib.Tactic.Choose

/-!
# Sharp weak one-third counting, conditional on the entropy profile

The only inverse input concerns unweighted finite subsets with small
difference sets. All energy, restriction, graph extraction, overlaps,
mass classes and summations below are for actual discrete masses.
-/

open Finset

noncomputable section

namespace EntropySlopes

theorem geometric_quadratic (T : Finset ℕ) :
    ∑ k ∈ T, (((k:ℝ)+1)^2 * (1/2:ℝ)^k) ≤ 12 := by
  have hs : T ⊆ range (T.sup id + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  have hsum (n : ℕ) :
      ∑ k ∈ range n, (((k:ℝ)+1)^2 * (1/2:ℝ)^k) =
        12 - (2*(n:ℝ)^2 + 8*n + 12) * (1/2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ, Nat.cast_succ]
      ring
  apply (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
  rw [hsum]
  exact sub_le_self _ (by positivity)

variable {α G : Type*} [DecidableEq α] [Fintype α] [AddCommGroup G] [DecidableEq G]
variable {f : ℕ → α → G} {μ : α → ℝ} {d K N : ℕ}
variable {s δ C p : ℝ}

/-- Count any selection of levels satisfying the energy threshold. -/
theorem large_levels (hμ : ∀ x, 0 ≤ μ x) (hp : 0 < p) (hC : 0 < C)
    (hcap : ∀ i ≤ N, Cap μ (f i) (scale s C i))
    (hcarry : ∀ i j, i ≤ j → Carries (f j) (f i) (2^d))
    (hprofile : ProjectionProfile f d K)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ)
    (T : Finset ℕ) (hT : ∀ i ∈ T, i ≤ N)
    (hE : ∀ i ∈ T, p^3 ≤ cellEnergy μ (f i) (scale s C i) univ) :
    δ * p * T.card ≤ 888 * mass μ univ * (budget d K)^2 := by
  classical
  have h (i : ℕ) (hi : i ∈ T) := energy_pack hμ (scale_pos s hC i)
     (hcap i (hT i hi)) hp (hE i hi)
  choose! k F hk using h
  let S := T.image k
  let U (r : ℕ) := T.filter fun i => k i = r
  have hs : (T.card : ℝ) = ∑ r ∈ S, ((U r).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise
      (show Set.MapsTo k (↑T) (↑S) from fun _ hi => mem_image_of_mem _ hi))
  have ha (r : ℕ) :
      δ*p*(U r).card ≤ 74*mass μ univ*(budget d K)^2*(((r:ℝ)+1)^2*(1/2:ℝ)^r) := by
    apply group_count hμ hp hC hcap hcarry hprofile hδ hd hg (U r)
      (fun i hi => hT i (mem_filter.mp hi).1) F
    intro i hi
    obtain ⟨hi',rfl⟩ := mem_filter.mp hi
    exact hk i hi'
  rw [hs, mul_sum]
  apply (sum_le_sum (fun r (_ : r ∈ S) => ha r)).trans
  rw [← mul_sum]
  have hm := mass_nonneg hμ univ
  exact (mul_le_mul_of_nonneg_left (geometric_quadratic S) (by positivity)).trans_eq (by ring)

/-- Dyadic specialization in actual Euclidean space. The cap is needed
only through N. The population does not have to be normalized. -/
theorem dyadic_weak_third {X : α → Fin d → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hp : 0 < p) (hC : 0 < C)
    (hcap : ∀ i ≤ N, Cap μ (dyad X i) (scale s C i))
    (hprofile : ProjectionProfile (dyad X) d K)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ) :
    δ * p * ((range (N+1)).filter fun i =>
      p^3 ≤ cellEnergy μ (dyad X i) (scale s C i) univ).card ≤
      888 * mass μ univ * (budget d K)^2 := by
  exact large_levels hμ hp hC hcap (fun _ _ h => dyad_carries X h)
    hprofile hδ hd hg _
    (fun _ hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))
    (fun _ hi => (mem_filter.mp hi).2)

end EntropySlopes
