import DependentRotations.WeakLetterCounts

/-!
# Short approximation using pairs with the same letter counts

Only the final product needs to lie in the compact subgroup. The letters of
each factor must have equal counts, but the individual factors need not be
elements of that subgroup.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter

variable {G I K α : Type*} [Group G] [Group I] [Group K] [MeasurableSpace G]
  [DecidableEq α] {μ : Measure G} {d : G → G → ℝ}

/-- The input is a group approximation, with no operators or probabilities. -/
def EqualCountNets (incl : G →* K) (d : G → G → ℝ) (v : α → K) (b : ℕ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ e C : ℝ, ∀ᶠ m : ℕ in atTop, ∃ M : ℕ,
    (M:ℝ) ≤ C * Real.log m ^ e ∧ ∀ g : G, ∃ h : G,
      ∃ l : List ((Fin b → α) × (Fin b → α)),
      d h g ≤ (m:ℝ)^(-B) ∧ l.length ≤ M ∧
      (∀ u ∈ l, counts (List.ofFn u.1) = counts (List.ofFn u.2)) ∧
      ratioProd (fun w => wordValue v (List.ofFn w)) l = incl h

theorem CosetData.marked_nets (c : CosetData K I μ d) {v : α → K} {b : ℕ}
    (h : EqualCountNets c.incl d v b) : (c.marked (Counts α)).GroupNets (markedLetter v) b := by
  intro B hB
  obtain ⟨e,C,he⟩ := h B hB
  refine ⟨e,C,?_⟩
  filter_upwards [he] with m hm
  obtain ⟨M,hM,hnet⟩ := hm
  refine ⟨M,hM,?_⟩
  intro g
  obtain ⟨g',l,hd,hl,hc,hr⟩ := hnet g
  refine ⟨g',l,hd,hl,?_⟩
  rw [ratioProd_marked v List.ofFn l hc, hr]
  rfl

def readCount (F : (α → ℤ) → K → ℝ) (k : Counts α × K) :=
  F (Multiplicative.toAdd k.1⁻¹) k.2

theorem readCount_inverse (F : (α → ℤ) → K → ℝ) (v : α → K) (w : List α) :
    readCount F (wordValue (markedLetter v) w)⁻¹ =
       F (counts w) (wordValue v w)⁻¹ := by
  simp only [wordValue_marked, readCount, Prod.fst_inv, Prod.snd_inv, inv_inv]
  rfl

theorem readCount_mul (F : (α → ℤ) → K → ℝ) (v : α → K) (w : List α) (y : K) :
    readCount F ((wordValue (markedLetter v) w)⁻¹ * (1,y)) =
       F (counts w) ((wordValue v w)⁻¹ * y) := by
  simp only [wordValue_marked, readCount, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul,
    Prod.snd_inv, mul_one, inv_inv]
  rfl

end DependentRotations.Mixing
