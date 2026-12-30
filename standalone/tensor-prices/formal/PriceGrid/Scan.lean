module

public import PriceGrid.Local

/-!
# Solving the finite array of checks

A column embeds the original sites O in the check sites Z. The unused
sites of each column are exactly its boundary ports. A maximal-disagreement
argument proves that the triangular sweep has at most one solution.
Local counting then proves existence for *every* prescribed right hand side.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]

abbrev Layout (J O Z : Type) := J → O ↪ Z

variable (g : Layout J O Z) (C : AddSubgroup ((j : J) → A j)) (w : J → ℝ)

/-- Every dependency of an internal digit is strictly higher. -/
def Ordered (height : Z → ℝ) : Prop :=
  ∀ (o : O) (i j : J), w j < w i → height (g j o) < height (g i o)

abbrev Outer (j : J) := {z : Z // z ∉ Set.range (g j)}
abbrev Boundary (A : J → Type) := (j : J) → Outer g j → A j
abbrev Frame := (O → C) × Boundary g A

/-- Read the row indexed by z from a choice of all internal codewords
and all external letters. -/
def readRow (x : Frame g C) (z : Z) (j : J) : A j :=
  if h : z ∈ Set.range (g j) then
    (x.1 h.choose).val j
  else x.2 j ⟨z, h⟩

@[simp] theorem readRow_inner (x : Frame g C) (o : O) (j : J) :
    readRow g C x (g j o) j = (x.1 o).val j := by
  have h : g j o ∈ Set.range (g j) := ⟨o, rfl⟩
  rw [readRow, dite_eq_left h, (g j).injective h.choose_spec]

@[simp] theorem readRow_outer (x : Frame g C) (j : J) (z : Outer g j) :
    readRow g C x z.val j = x.2 j z := by
  rw [readRow, dite_eq_right z.property]

theorem readRow_injective : Function.Injective (readRow g C) := by
  intro x y h
  apply Prod.ext
  · funext o
    apply Subtype.ext
    funext j
    simpa only [readRow_inner] using congrFun (congrFun h (g j o)) j
  · funext j z
    simpa only [readRow_outer] using congrFun (congrFun h z.val) j

def boundaryDigits (a : Boundary g A) : Boundary g (Digit C w) :=
  fun j z => digit C w j (a j z)

variable [Fintype J] (P : ∀ j, Port (A j))

/-- Measured check labels. This map does not depend on the direction. -/
def checks (x : Frame g C) : Z → AddChar C ℂ :=
  fun z => syndrome C P (readRow g C x z)

def scan (x : Frame g C) : (Z → AddChar C ℂ) × Boundary g (Digit C w) :=
  (checks g C P x, boundaryDigits g C w x.2)

/-- A row is uniquely determined by its syndrome, its boundary digits,
and the rows above it. This is the triangular step of the scan. -/
theorem row_step (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) {x y : Frame g C} (z : Z)
    (he : checks g C P x z = checks g C P y z)
    (hb : boundaryDigits g C w x.2 = boundaryDigits g C w y.2)
    (hhi : ∀ z', height z < height z' → readRow g C x z' = readRow g C y z') :
    readRow g C x z = readRow g C y z := by
  apply router_injective C w P hw
  apply Prod.ext he
  change (fun j => digit C w j (readRow g C x z j)) =
    fun j => digit C w j (readRow g C y z j)
  funext j
  by_cases hz : z ∈ Set.range (g j)
  · obtain ⟨o, rfl⟩ := hz
    rw [readRow_inner, readRow_inner]
    refine digit_eq_of_above C w j (x.1 o) (y.1 o) fun i hi => ?_
    simpa only [readRow_inner] using congrFun (hhi (g i o) (hg o i j hi)) i
  · let v : Outer g j := ⟨z, hz⟩
    have h := congrFun (congrFun hb j) v
    change digit C w j (x.2 j v) = digit C w j (y.2 j v) at h
    rwa [← readRow_outer, ← readRow_outer] at h

variable [Fintype Z]

theorem scan_injective (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) : Function.Injective (scan g C w P) := by
  intro x y h
  apply readRow_injective
  by_contra hn
  have hd : ∃ z, readRow g C x z ≠ readRow g C y z := by
    by_contra! h'
    exact hn (funext h')
  let s := Finset.univ.filter fun z => readRow g C x z ≠ readRow g C y z
  obtain ⟨z, hz, hm⟩ := s.exists_max_image height (by simpa [s, Finset.Nonempty] using hd)
  apply (Finset.mem_filter.mp hz).2
  refine row_step g C w P hw hg z (congrFun (congrArg Prod.fst h) z)
    (congrArg Prod.snd h) fun z' hi => ?_
  by_contra hne
  exact hi.not_ge (hm z' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

variable [Fintype O]

omit [Fintype J] in
theorem card_outer (j : J) :
    Fintype.card (Outer g j) = Fintype.card Z - Fintype.card O := by
  unfold Outer
  rw [Fintype.card_subtype_compl]
  exact congrArg (Fintype.card Z - ·)
    (Fintype.card_congr (Equiv.ofInjective (g j) (g j).injective)).symm

theorem card_boundary (A : J → Type) [∀ j, Fintype (A j)] :
    Fintype.card (Boundary g A) =
      Fintype.card ((j : J) → A j) ^ (Fintype.card Z - Fintype.card O) := by
  unfold Boundary
  rw [Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fun, card_outer, Finset.prod_pow]

variable [∀ j, Fintype (A j)]

theorem scan_bijective (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) : Function.Bijective (scan g C w P) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨scan_injective g C w P hw hg, ?_⟩
  unfold Frame
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    AddChar.card_eq, card_boundary, card_boundary, card_digits C w P hw, mul_pow, ← mul_assoc,
    ← pow_add]
  rcases isEmpty_or_nonempty J with h | h
  · have hc : Fintype.card C = 1 := Fintype.card_eq_one_iff.mpr
      ⟨0, fun x => Subtype.ext (funext fun i => isEmptyElim i)⟩
    simp [hc]
  · obtain ⟨j⟩ := h
    rw [Nat.add_sub_of_le (Fintype.card_le_of_injective _ (g j).injective)]

/-- Any full set of nonhomogeneous checks and any family of external
digits have exactly one joint assignment, with no consistent-syndrome assumption. -/
theorem scan_unique (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) (h : Z → AddChar C ℂ) (d : Boundary g (Digit C w)) :
    ∃! x : Frame g C, checks g C P x = h ∧ boundaryDigits g C w x.2 = d := by
  obtain ⟨x, hx⟩ := (scan_bijective g C w P hw hg).surjective (h,d)
  refine ⟨x, ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩, ?_⟩
  rintro y ⟨hy,hd⟩
  apply scan_injective g C w P hw hg
  rw [hx]
  exact Prod.ext hy hd

end PhasePrices.Grid
