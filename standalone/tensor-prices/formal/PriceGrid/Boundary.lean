module

public import PriceGrid.Scan

/-!
# The external word alphabet

A prescribed syndrome has a fixed external support, independent of the
direction. All allowable directions provide factorizations of this same
support into independent digits, each read on just one external port.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (g : Layout J O Z) (C : AddSubgroup ((j : J) → A j)) (w : J → ℝ)
variable [Fintype J] (P : ∀ j, Port (A j)) (h : Z → AddChar C ℂ)

/-- The set of external words, with no direction specified. -/
def external : Set (Boundary g A) := {y | ∃ c : O → C, checks g C P (c,y) = h}

variable [Fintype Z]

theorem unique_interior (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) {y : Boundary g A} (hy : y ∈ external g C P h) :
    ∃! c : O → C, checks g C P (c,y) = h := by
  obtain ⟨c, hc⟩ := hy
  refine ⟨c,hc,fun b hb => ?_⟩
  have e : (b,y) = (c,y) :=
    scan_injective g C w P hw hg (Prod.ext (hb.trans hc.symm) rfl)
  exact congrArg Prod.fst e

variable [Fintype O] [∀ j, Fintype (A j)]

theorem boundary_bijective (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) :
    Function.Bijective (fun y : external g C P h => boundaryDigits g C w y.val) := by
  constructor
  · rintro ⟨x, a, ha⟩ ⟨y, b, hb⟩ he
    apply Subtype.ext
    have e : (a,x) = (b,y) :=
      scan_injective g C w P hw hg (Prod.ext (ha.trans hb.symm) he)
    exact congrArg Prod.snd e
  · intro d
    obtain ⟨x, hx, _⟩ := scan_unique g C w P hw hg h d
    exact ⟨⟨x.2, x.1, hx.1⟩,hx.2⟩

/-- The cardinality of one check fiber, written without directions. -/
def alphabetIndex : ℕ := Fintype.card ((j : J) → A j) / Fintype.card C

include P in
omit [Fintype O] [Fintype Z] in
theorem card_digit_alphabet (hw : Function.Injective w) :
    Fintype.card ((j : J) → Digit C w j) = alphabetIndex C := by
  rw [alphabetIndex, card_digits C w P hw, Nat.mul_div_cancel_left _ Fintype.card_pos]

theorem card_external (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) :
    Fintype.card (external g C P h) =
      alphabetIndex C ^ (Fintype.card Z - Fintype.card O) := by
  rw [Fintype.card_congr (Equiv.ofBijective _ (boundary_bijective g C w P h hw hg)),
    card_boundary, card_digit_alphabet C w P hw]

/-- Raw coefficient of one outcome, before normalizing the input and
the local transform. The phase may depend on the entire assignment. -/
def coefficient (f : Frame g C → ℂ) (y : Boundary g A) : ℂ :=
  ∑ c : O → C, if checks g C P (c,y) = h then f (c,y) else 0

theorem coefficient_of_check (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) (f : Frame g C → ℂ) (y : Boundary g A) (c : O → C)
    (hc : checks g C P (c,y) = h) :
    coefficient g C P h f y = f (c,y) := by
  unfold coefficient
  rw [Fintype.sum_eq_single c, ite_eq_left hc]
  intro b hb
  apply ite_eq_right
  intro e
  exact hb ((unique_interior g C w P h hw hg ⟨c,hc⟩).unique e hc)

theorem coefficient_norm (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) (f : Frame g C → ℂ) (hf : ∀ x, ‖f x‖ = 1)
    (y : Boundary g A) :
    ‖coefficient g C P h f y‖ = if y ∈ external g C P h then 1 else 0 := by
  split
  next hy =>
    obtain ⟨c,hc⟩ := hy
    rw [coefficient_of_check g C w P h hw hg f y c hc, hf]
  next hy =>
    have hne : ∀ c, checks g C P (c,y) ≠ h := fun c hc => hy ⟨c,hc⟩
    simp [coefficient, hne]

/-- Every branch has the same squared mass, since every external letter
in its support has exactly one contributing interior. -/
theorem total_mass (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) (f : Frame g C → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    ∑ y, ‖coefficient g C P h f y‖ ^ 2 =
      (alphabetIndex C : ℝ) ^ (Fintype.card Z - Fintype.card O) := by
  have he : (∑ y, ‖coefficient g C P h f y‖ ^ 2) =
      ∑ y : Boundary g A, if y ∈ external g C P h then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    rw [coefficient_norm g C w P h hw hg f hf y]
    split <;> simp
  rw [he, Finset.sum_boole, ← Fintype.card_subtype, card_external g C w P h hw hg,
    Nat.cast_pow]

end PhasePrices.Grid
