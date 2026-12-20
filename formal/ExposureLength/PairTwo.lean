import ExposureLength.PairChoice

/-! The one-form and two-form stability tests each hold on the
product exactly when they hold separately on both factors. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem contact_side (hk : ConeHyp K) (hl : ConeHyp L) (hm : m ≤ 1)
    (hc : ContactTest (K ×ˢ L) m) : ContactTest K m ∨ ContactTest L m := by
  obtain ⟨g,hg,X,hx,hr,_,hh⟩ := hc
  obtain ⟨f,hf,h0,hn,he⟩ := take_one (cone hk hl) hr g hm
  rw [he] at hh
  rcases choose_limit hk hl hg hf hx hn hh with ht|ht
  · refine Or.inl (part_test hk (left_pos hl hg) ?_ ?_ ht)
    · exact fun x hx => hf (x,0) ⟨⟨hx.1,hl.zero⟩,hx.2⟩
    intro hz
    rw [h0 hz]
    rfl
  refine Or.inr (part_test hl (right_pos hk hg) ?_ ?_ ht)
  · exact fun y hy => hf (0,y) ⟨⟨hk.zero,hy.1⟩,hy.2⟩
  intro hz
  rw [h0 hz]
  rfl

theorem stable_small (hk : ConeHyp K) (hl : ConeHyp L) (hm : m ≤ 1) :
    StableFor (K ×ˢ L) (Fin (m+1)) ↔
      StableFor K (Fin (m+1)) ∧ StableFor L (Fin (m+1)) := by
  refine ⟨stable_factors hk hl,?_⟩
  rintro ⟨ha,hb⟩
  by_contra hs
  rcases contact_side hk hl hm ((contact_iff (cone hk hl)).mp hs) with h|h
  · exact h.failure hk ha
  exact h.failure hl hb

end TangentChains.Pair
