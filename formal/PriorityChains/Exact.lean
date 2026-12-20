import PriorityChains.Slack

/-!
A necessary and sufficient equality criterion at every node. The terminal
budget is part of the criterion, so all full orders have the same cost.
-/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {T : ι → Set Ω} {h w : ι → ℝ}

def exactTree (μ : Measure Ω) (T : ι → Set Ω) (h w : ι → ℝ) :
    ℕ → Finset ι → (ℝ → ℝ) → ℝ → ℝ → Prop
  | 0, _, _, _, D => D = 0
  | n+1, S, f, s, D => ∀ i ∈ S,
    let p := w i / total w S
    let b := μ.real (available T (i,S))
    f (total h S) = s*p*b ∧
      exactTree μ T h w n (S.erase i) (step f (total h S)) (s*p/h i) (D-h i*b^2)

theorem exact_iff (hh : ∀ i, 0 < h i) (hw : ∀ i, 0 < w i)
    (hT : ∀ i, MeasurableSet (T i)) (S : Finset ι) (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (D : ℝ) :
    exactTree μ T h w S.card S f s D ↔ charges μ T h S D ∧ gap μ T h w S f s D = 0 := by
  induction S using Finset.strongInductionOn generalizing f s D with
  | _ S ih =>
    by_cases he : S = ∅
    · subst S
      simp only [card_empty,exactTree,gap,bound,mass_empty,mul_zero,sub_zero,zero_add,
        mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),hs,false_or]
      exact ⟨fun hd => ⟨by intro E _ _ _; simp [hd],hd⟩,fun hd => hd.2⟩
    have hn := nonempty_iff_ne_empty.mpr he
    have hW : 0 < total w S := sum_pos (fun i _ => hw i) hn
    have hp (i : ι) : 0 < w i / total w S := div_pos (hw i) hW
    have hc : S.card = S.card-1+1 := by
      have := card_pos.mpr hn
      omega
    rw [hc,exactTree,gap_eq hh hw hT hn]
    have hi' (i : ι) (hi : i ∈ S) := ih (S.erase i) (erase_ssubset hi)
      (step f (total h S)) (div_ne_zero (mul_ne_zero hs (hp i).ne') (hh i).ne')
      (D-h i*(μ.real (available T (i,S)))^2)
    constructor
    · intro hx
      dsimp only at hx
      have sub (i : ι) (hi : i ∈ S) := (hi' i hi).mp (by
        rw [card_erase_of_mem hi]
        exact (hx i hi).2)
      refine ⟨charges.of_after hh hT hn (fun i hi => (sub i hi).1),sum_eq_zero ?_⟩
      intro i hi
      dsimp only [residual]
      rw [summand,(sub i hi).2,(hx i hi).1,sub_self]
      ring
    · rintro ⟨hd,hg⟩
      have hb (i : ι) (hi : i ∈ S) := gap_nonneg hh hw hT (hd.after hT hi)
        (step f (total h S)) (s*(w i / total w S)/h i)
      have hm (i : ι) (hi : i ∈ S) : 0 ≤ residual μ T h w S f s D i :=
        div_nonneg (summand_nonneg (hh i) (hb i hi) _ _ _) (hp i).le
      intro i hi
      have hz := (sum_eq_zero_iff_of_nonneg hm).mp hg i hi
      dsimp only [residual] at hz
      rw [div_eq_zero_iff] at hz
      have hk := (summand_zero (hh i) (hb i hi)).mp (hz.resolve_right (hp i).ne')
      have hchild := (hi' i hi).mpr ⟨hd.after hT hi,hk.2⟩
      rw [card_erase_of_mem hi] at hchild
      exact ⟨hk.1,hchild⟩

end PriorityChains
