import CutOverlaps.LineAffineTail
import Mathlib.Topology.Order.IntermediateValue

/-!
One test per letter. If a letter fixes the chosen point, precompose
it on the left with a single letter moving that point. The moving
letter has its own test and can be cancelled.
-/

noncomputable section
open Set Function

namespace CutOverlaps.Line

variable {A : Type*} {f : A → ℝ → ℝ} {i j : A} {c : ℝ}

/-- The constants and unbounded sets of exponents may vary with the letter. -/
def Tests (f : A → ℝ → ℝ) (i j : A) (c : ℝ) : Prop :=
  ∀ k, (f k c ≠ c → Repeated (f i) (f k) c) ∧
    (f k c = c → Repeated (f i) (f j ∘ f k) c)

theorem Tests.straighten (checks : Tests f i j c) (sys : Interval f)
    (hc : c ∈ segment) (fixed : f i c = c) (moves : f j c ≠ c) :
    ∃ q : Chart f, AnalyticOnNhd ℝ q.h segment ∧
      (∀ x ∈ segment, deriv q.h x ≠ 0) ∧ q.h c = 0 := by
  obtain ⟨q⟩ := sys.linearizer i hc fixed
  have give {P : ℝ → ℝ} := q.affine_tail (P := P) hc (sys.forward i) (sys.analytic i) (sys.slope i c hc)
  have moving (k : A) (ne : f k c ≠ c) :=
    give (sys.forward k) (sys.analytic k) ne ((checks k).1 ne)
  obtain ⟨u,ju⟩ := moving j moves
  have un : u ≠ 0 := by
    intro e
    have h := ju c hc
    rw [e,zero_mul] at h
    exact mul_ne_zero (q.regular _ (sys.forward j hc)) (abs_pos.mp (sys.slope j c hc).1) h
  have all (k : A) : ∃ m : ℝ, ∀ x ∈ segment,
      deriv q.h (f k x) * deriv (f k) x = m * deriv q.h x := by
    by_cases same : f k c = c
    · have ne : (f j ∘ f k) c ≠ c := by rw [comp_apply,same]; exact moves
      obtain ⟨v,kv⟩ := give ((sys.forward j).comp (sys.forward k))
        ((sys.analytic j).comp (sys.analytic k) (sys.forward k)) ne ((checks k).2 same)
      refine ⟨v/u,fun x hx => ?_⟩
      have h := kv x hx
      rw [comp_apply,deriv_comp x (sys.analytic j _ (sys.forward k hx)).differentiableAt
        (sys.analytic k _ hx).differentiableAt,← mul_assoc,ju _ (sys.forward k hx),
        mul_assoc] at h
      apply mul_left_cancel₀ un
      rw [h,← mul_assoc,mul_div_cancel₀ _ un]
    exact moving k same
  choose m hm using all
  have size (k : A) : 0 < |m k| ∧ |m k| < 1 := by
    obtain ⟨x,hx,fix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
      (sys.analytic k).continuousOn zero_le_one (sys.forward k)
    have h := hm k x hx
    rw [fix.eq,mul_comm (m k)] at h
    rw [← mul_left_cancel₀ (q.regular x hx) h]
    exact sys.slope k x hx
  exact ⟨⟨q.h,m,size,q.C,q.pos,q.upper,q.lower,
    fun k => q.differences (sys.forward k) (sys.analytic k) (hm k)⟩,
    q.analytic,q.regular,q.center⟩

end CutOverlaps.Line
