module

public import PriceGrid.Scan

/-!
# The descending recurrence

This is a well-founded sweep of the check sites. Prefix completion is
local to a single original copy. The recurrence uses no global inverse.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (g : Layout J O Z) (C : AddSubgroup ((j : J) → A j)) (w : J → ℝ)
variable (height : Z → ℝ)

/-- Earlier rows in descending order. -/
abbrev History (A : J → Type) (z : Z) :=
  (z' : Z) → height z < height z' → (j : J) → A j

/-- An internal prefix fixes the next digit, even when the full letter
has not yet been determined. Inputs without any possible completion
use a default. That case cannot occur along a genuine sweep. -/
def localDigits (d : Boundary g (Digit C w)) (z : Z) (r : History height A z) (j : J) :
    Digit C w j :=
  if hz : z ∈ Set.range (g j) then
    let o := hz.choose
    if h : ∃ c : C, ∀ (i : J) (lt : height z < height (g i o)),
        c.val i = r (g i o) lt i then
      digit C w j (h.choose.val j)
    else 0
  else d j ⟨z, hz⟩

theorem localDigits_correct (hg : Ordered g w height) (x : Frame g C) (z : Z) :
    localDigits g C w height (boundaryDigits g C w x.2) z
      (fun z' _ => readRow g C x z') =
    fun j => digit C w j (readRow g C x z j) := by
  funext j
  unfold localDigits
  split
  next hz =>
    dsimp only
    split
    next h =>
      have hr : readRow g C x z j = (x.1 hz.choose).val j := by
        rw [readRow, dite_eq_left hz]
      rw [hr]
      apply digit_eq_of_above
      intro i hi
      have lt : height z < height (g i hz.choose) := by
        exact (congrArg height hz.choose_spec).symm.trans_lt (hg hz.choose i j hi)
      exact (h.choose_spec i lt).trans (readRow_inner g C x hz.choose i)
    next h =>
      exact False.elim (h ⟨x.1 hz.choose, fun i _ => (readRow_inner g C x hz.choose i).symm⟩)
  next hz =>
    rw [readRow, dite_eq_right hz]
    rfl

variable [Fintype J] [∀ j, Fintype (A j)]
variable (P : ∀ j, Port (A j)) (hw : Function.Injective w)
variable (h : Z → AddChar C ℂ) (d : Boundary g (Digit C w))

/-- Compute the next row from the local syndrome and the current digits. -/
def nextRow (z : Z) (r : History height A z) : (j : J) → A j :=
  (Equiv.ofBijective (router C w P) (router_bijective C w P hw)).symm
    (h z, localDigits g C w height d z r)

variable [Fintype Z]

theorem descends : WellFounded (fun z' z => height z < height z') := by
  let _ : IsTrans Z (fun z' z => height z < height z') :=
    ⟨fun _ _ _ ha hb => lt_trans hb ha⟩
  let _ : Std.Irrefl (fun z' z => height z < height z') :=
    ⟨fun _ => lt_irrefl _⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

def sweep (z : Z) : (j : J) → A j :=
  (descends height).fix (C := fun _ => (j : J) → A j)
    (nextRow g C w height P hw h d) z

theorem sweep_eq (z : Z) :
    sweep g C w height P hw h d z =
    nextRow g C w height P hw h d z (fun z' _ => sweep g C w height P hw h d z') := by
  unfold sweep
  rw [WellFounded.fix_eq]

theorem sweep_reads (hg : Ordered g w height) (x : Frame g C) (z : Z) :
    sweep g C w height P hw (checks g C P x) (boundaryDigits g C w x.2) z =
      readRow g C x z := by
  induction z using (descends height).induction with
  | h z ih =>
    rw [sweep_eq]
    have he : (fun z' (_ : height z < height z') =>
        sweep g C w height P hw (checks g C P x) (boundaryDigits g C w x.2) z') =
        (fun z' (_ : height z < height z') => readRow g C x z') :=
      funext fun z' => funext fun h' => ih z' h'
    rw [he, nextRow, localDigits_correct g C w height hg x]
    exact (Equiv.ofBijective (router C w P) (router_bijective C w P hw)).symm_apply_apply
      (readRow g C x z)

variable [Fintype O]

/-- For arbitrary data the recursive table comes from exactly one legal
frame, and that frame has the prescribed checks and boundary digits. -/
theorem sweep_correct (hg : Ordered g w height) :
    ∃! x : Frame g C, checks g C P x = h ∧ boundaryDigits g C w x.2 = d ∧
      sweep g C w height P hw h d = readRow g C x := by
  obtain ⟨x, hx, hu⟩ := scan_unique g C w P hw hg h d
  refine ⟨x, ⟨hx.1, hx.2, ?_⟩, fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩
  rw [← hx.1, ← hx.2]
  exact funext (sweep_reads g C w height P hw hg x)

end PhasePrices.Grid
