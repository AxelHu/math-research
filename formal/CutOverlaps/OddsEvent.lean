import CutOverlaps.OddsRows

/-! A sum cell admits two descriptions of the same
binary event. Each row can therefore use the two
marginal masses from different coordinates. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Dictionary.Odds
open Cells Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (C A : Set Ω)

def quote (M u v : ℝ) (hit : Prop) :=
  if hit then root M u * root M v else root M (M-u) * root M (M-v)

theorem payment (Y : Cells Ω) {B : Set Ω} (part : B ∈ Y.parts)
    (G : Set Ω) (same : ∀ x ∈ B, x ∈ A ↔ x ∈ G)
    (f : Ω → ℝ) (cost : ∀ x ∈ B,
      f x = quote (μ.real C) (μ.real (C ∩ A)) (μ.real (C ∩ G)) (x ∈ A)) :
    (∫ x in C ∩ B, score μ C (test A) Y x ∂μ) ≤ 4*(∫ x in C ∩ B, f x ∂μ) := by
  let M := μ.real C
  let u := μ.real (C ∩ A)
  let v := μ.real (C ∩ G)
  have toA : μ.real ((C ∩ B) ∩ A) ≤ u :=
    measureReal_mono fun _ h => ⟨h.1.1,h.2⟩
  have toG : μ.real ((C ∩ B) ∩ A) ≤ v :=
    measureReal_mono fun x h => ⟨h.1.1,(same x h.1.2).mp h.2⟩
  have offA : μ.real ((C ∩ B) ∩ Aᶜ) ≤ M-u := by
    have h := totals μ C A
    refine (measureReal_mono (show (C ∩ B) ∩ Aᶜ ⊆ C ∩ Aᶜ from
      fun _ z => ⟨z.1.1,z.2⟩)).trans_eq ?_
    unfold M u
    linarith only [h]
  have offG : μ.real ((C ∩ B) ∩ Aᶜ) ≤ M-v := by
    have h := totals μ C G
    refine (measureReal_mono (show (C ∩ B) ∩ Aᶜ ⊆ C ∩ Gᶜ from
      fun x z => ⟨z.1.1,fun g => z.2 ((same x z.1.2).mpr g)⟩)).trans_eq ?_
    unfold M v
    linarith only [h]
  have yes (x) (hx : x ∈ C ∩ B) (h : x ∈ A) : f x = root M u * root M v := by
    rw [cost _ hx.2,quote,if_pos h]
  have no (x) (hx : x ∈ C ∩ B) (h : x ∉ A) : f x = root M (M-u) * root M (M-v) := by
    rw [cost _ hx.2,quote,if_neg h]
  rw [one_row μ C A Y part,totals μ (C ∩ B) A,two_pieces μ _ _ yes no]
  exact price measureReal_nonneg measureReal_nonneg toA toG offA offG

end CutOverlaps.Dictionary.Odds
