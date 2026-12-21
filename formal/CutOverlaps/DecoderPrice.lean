import CutOverlaps.TrimReadings
import CutOverlaps.ProfileCost

/-! Conditional entropy of a fixed reading which can be
decoded on a large event. The exceptional probability is chosen
after the finite reading, so the final loss is absolute. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P Q : Cells Ω} {B : Set Ω} {q : ℕ}

theorem decoded_price (mB : MeasurableSet B) (hq : 0 < q) (full : Lists P Q q)
    (decode_on : ∀ x ∈ B, B ∩ Q.atPoint x ⊆ P.atPoint x) :
    entropy μ univ P Q ≤ 1 + μ.real Bᶜ * bits (1/q) := by
  have rule : Decoder B ∅ P Q :=
    ⟨fun _ h => False.elim h.2,fun x h => decode_on x h.1⟩
  have zero := decode μ mB MeasurableSet.empty rule
  rw [inter_empty] at zero
  have free : entropy μ B P Q = 0 := zero.trans (by simp [entropy])
  have r := reveal μ mB P Q (Q.pair P) (Q.fst P) (Q.snd P)
  have upper := binary_bound μ _ Q (flag_size mB)
  rw [probReal_univ] at upper
  have nn := entropy_nonneg μ MeasurableSet.univ (flag B mB) (Q.pair P)
  linarith only [r,free,full.price μ hq mB.compl,upper,nn]

theorem reading_list (Y : Observation Ω X) (R : Cells X) (Q : Cells Ω) :
    Lists (Y.read R) Q (R.parts.card+1) := by
  intro x
  refine ⟨R.parts.image (fun U => Y.value ⁻¹' U),
    Finset.card_image_le.trans (Nat.le_succ _),?_⟩
  intro y _
  exact Finset.mem_image.mpr
    ⟨R.atPoint (Y.value y),R.finite.mem_toFinset.mpr (mem_range_self _),rfl⟩

theorem two_bits (q : ℕ) (hq : 0 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, a ≤ ε+ε → 1+a*bits (1/q) ≤ 2 := by
  have nn := Grid.list_price_nonneg hq
  let d := bits (1/q)
  let ε := 1/(2*(1+d))
  have p : 0 < 1+d := add_pos_of_pos_of_nonneg one_pos nn
  have pos : 0 < ε := by unfold ε; positivity
  refine ⟨ε,pos,?_⟩
  intro a ha
  have eq : (ε+ε)*(1+d) = 1 := by unfold ε; field_simp; norm_num
  have paid := mul_le_mul_of_nonneg_right ha nn
  unfold d at eq
  linarith only [eq,paid,pos]

end CutOverlaps.Cells
