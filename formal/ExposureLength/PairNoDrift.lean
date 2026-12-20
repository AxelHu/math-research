import ExposureLength.PairPivot

/-! Pointwise absence of drift at every support implies a
uniform bound at each fixed support and rules out escaping contacts. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


variable [FiniteDimensional ℝ E]

theorem control_induction (hd : ¬drift K) (F : Finset E) (S : Set E)
    (hs : ∀ w : E →L[ℝ] ℝ, (∀ x ∈ S, w x = 0) → (∀ x ∈ F, w x = 0) → w = 0) :
    ∀ a ∈ DualPos K, control K S a := by
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    intro a ha
    refine control_of_local ha ?_
    intro w hw hw0
    have hz : ∃ z ∈ F, w z ≠ 0 := by
      by_contra! h
      exact hw0 (hs w hw.1 h)
    obtain ⟨z,hz,he⟩ := hz
    refine local_of_control hd ha hw he (ih (F.erase z) (Finset.erase_ssubset hz) _ ?_)
    intro q hq hq'
    apply hs q (fun x hx => hq x (Set.mem_insert_of_mem _ hx))
    intro x hx
    by_cases heq : x = z
    · exact hq x (Set.mem_insert_iff.mpr (Or.inl heq))
    exact hq' x (Finset.mem_erase.mpr ⟨heq,hx⟩)

theorem global_control (hd : ¬drift K) (ha : u ∈ DualPos K) : control K ∅ u := by
  obtain ⟨F,_,hs⟩ := ChainOptima.Positive.spanning_tests (Set.univ : Set E)
  refine control_induction hd F ∅ ?_ u ha
  intro w _ hw
  exact ContinuousLinearMap.ext fun x => hs w.toLinearMap hw x (Set.mem_univ _)

theorem no_drift_no_escape (hd : ¬drift K) : ¬escape K := by
  rintro ⟨a,ha,hn⟩
  obtain ⟨c,hc,hh⟩ := global_control hd ha
  obtain ⟨q,hq,hsmall,x,hx,h0,hp⟩ := hn (1/c) (one_div_pos.mpr hc)
  let w := LinearMap.toContinuousLinearMap (a-q)
  have hw : w ∈ admissible K ∅ a := by
    refine ⟨by simp,fun y hy he => ?_⟩
    change a y - q y ≤ 0
    exact sub_nonpos.mpr (he.trans_le (hq y hy))
  have he := hh w hw x hx
  have hnorm : ‖w‖ < 1 / c := by
    unfold w
    rw [← neg_sub q a,map_neg,norm_neg]
    exact hsmall
  have hlt : c * ‖w‖ < 1 := (lt_div_iff₀' hc).mp hnorm
  have hnear := he.trans_lt (mul_lt_mul_of_pos_right hlt hp)
  change a x - q x < 1 * a x at hnear
  rw [h0,sub_zero,one_mul] at hnear
  exact hnear.false

end TangentChains.Pair
