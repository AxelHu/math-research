module

public import PriceGrid.Digits

/-!
# A single check in arbitrary direction

The syndrome of a local row is a character of the original code.
Two distinct rows of identical syndrome must differ in at least one
of the free quotient digits. The cardinality argument proves existence
for every syndrome and all digits without assuming a decoder.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (C : AddSubgroup ((j : J) → A j)) (w : J → ℝ)

/-- The choices at coordinate j after fixing all strictly higher coordinates. -/
def kernelAt (j : J) : AddSubgroup (A j) where
  carrier := {a | ∃ c : C, c.val j = a ∧ ∀ i, w j < w i → c.val i = 0}
  zero_mem' := ⟨0, rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
    refine ⟨x + y, ?_, ?_⟩
    · exact congrArg₂ (· + ·) hx hy
    · intro i hi
      change x.val i + y.val i = 0
      rw [ex i hi, ey i hi, add_zero]
  neg_mem' := by
    rintro a ⟨x, hx, ex⟩
    refine ⟨-x, congrArg Neg.neg hx, ?_⟩
    intro i hi
    change -x.val i = 0
    rw [ex i hi, neg_zero]

abbrev Digit (j : J) := A j ⧸ kernelAt C w j

def digit (j : J) (x : A j) : Digit C w j := QuotientAddGroup.mk x

theorem digit_eq_iff (j : J) (x y : A j) :
    digit C w j x = digit C w j y ↔ x - y ∈ kernelAt C w j := by
  rw [eq_comm, digit, digit, QuotientAddGroup.eq, sub_eq_neg_add]

theorem digit_eq_of_above (j : J) (x y : C)
    (h : ∀ i, w j < w i → x.val i = y.val i) :
    digit C w j (x.val j) = digit C w j (y.val j) := by
  apply (digit_eq_iff C w j _ _).mpr
  exact ⟨x - y, rfl, fun i hi => sub_eq_zero.mpr (h i hi)⟩

/-- For a symbol, the quotient digit and its displacement from a fixed
coset representative together recover the symbol. -/
def offset (j : J) (x : A j) : kernelAt C w j :=
  ⟨x - (digit C w j x).out, (digit_eq_iff C w j _ _).mp
    (QuotientAddGroup.out_eq' (digit C w j x)).symm⟩

theorem digit_offset_unique (j : J) {x y : A j}
    (h : digit C w j x = digit C w j y) (he : offset C w j x = offset C w j y) :
    x = y := by
  have e := congrArg Subtype.val he
  change x - (digit C w j x).out = y - (digit C w j y).out at e
  rw [h] at e
  exact sub_left_inj.mp e

variable [Fintype J]

theorem offset_injective :
    Function.Injective (fun x : C => fun j => offset C w j (x.val j)) := by
  intro x y h
  by_contra hn
  have hd : ∃ j, x.val j ≠ y.val j := by
    by_contra! he
    exact hn (Subtype.ext (funext he))
  let s := Finset.univ.filter fun j => x.val j ≠ y.val j
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image w (by simpa [s, Finset.Nonempty] using hd)
  apply (Finset.mem_filter.mp hj).2
  refine digit_offset_unique C w j (digit_eq_of_above C w j x y ?_) (congrFun h j)
  intro i hi
  by_contra hne
  exact hi.not_ge (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

/-- A common check for every direction. Changing the direction only
changes the free digits, never the syndrome. -/
def syndrome (P : ∀ j, Port (A j)) (y : (j : J) → A j) : AddChar C ℂ where
  toFun c := ∏ j, (P j).row (y j) (c.val j)
  map_zero_eq_one' := by simp [AddChar.map_zero_eq_one]
  map_add_eq_mul' := by
    intro c d
    change (∏ j, (P j).row (y j) (c.val j + d.val j)) = _
    simp only [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

def router (P : ∀ j, Port (A j)) (y : (j : J) → A j) :
    AddChar C ℂ × ((j : J) → Digit C w j) :=
  (syndrome C P y, fun j => digit C w j (y j))

private theorem char_nonzero {G : Type} [AddCommGroup G] (f : AddChar G ℂ) (x : G) :
    f x ≠ 0 := by
  intro e
  have he := f.map_add_eq_mul x (-x)
  simp [e, AddChar.map_zero_eq_one] at he

/-- Same syndrome and same strict suffix imply equality of the two
characters restricted to the innovation subgroup. -/
theorem suffix_pair (P : ∀ j, Port (A j)) (hw : Function.Injective w)
    {x y : (i : J) → A i} (he : syndrome C P x = syndrome C P y) (j : J)
    (hs : ∀ i, w i < w j → x i = y i) (a : A j) (ha : a ∈ kernelAt C w j) :
    (P j).row (x j) a = (P j).row (y j) a := by
  obtain ⟨c, hc, habove⟩ := ha
  rw [← hc]
  have e : (∏ i, (P i).row (x i) (c.val i)) = ∏ i, (P i).row (y i) (c.val i) :=
    congrArg (fun f : AddChar C ℂ => f c) he
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => (P i).row (y i) (c.val i)) (Finset.mem_univ j)] at e
  have er : (∏ i ∈ Finset.univ.erase j, (P i).row (x i) (c.val i)) =
      ∏ i ∈ Finset.univ.erase j, (P i).row (y i) (c.val i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    by_cases hx : x i = y i
    · rw [hx]
    have hl : w j < w i := lt_of_le_of_ne
      (le_of_not_gt (fun hi' => hx (hs i hi')))
      (fun e => (Finset.mem_erase.mp hi).1 (hw e.symm))
    rw [habove i hl, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
  rw [er] at e
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ => char_nonzero _ _) e

/-- On a low set, the digits can be inverted using only the syndrome.
This is the reverse coordinate order inside one check site. -/
theorem lower_unique (P : ∀ j, Port (A j)) (hw : Function.Injective w)
    {x y : (i : J) → A i} (he : syndrome C P x = syndrome C P y)
    (s : J → Prop) (hs : ∀ i j, s j → w i < w j → s i)
    (hd : ∀ i, s i → digit C w i (x i) = digit C w i (y i)) :
    ∀ i, s i → x i = y i := by
  by_contra! hn
  let b := Finset.univ.filter fun i => s i ∧ x i ≠ y i
  obtain ⟨j,hj,hm⟩ := b.exists_min_image w (by simpa [b, Finset.Nonempty] using hn)
  obtain ⟨hj',hne⟩ := (Finset.mem_filter.mp hj).2
  apply hne
  apply (P j).separates
  refine suffix_pair C w P hw he j ?_ _ ((digit_eq_iff C w j _ _).mp (hd _ hj'))
  intro i hi
  by_contra hxy
  exact hi.not_ge (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs i j hj' hi, hxy⟩))

theorem router_injective (P : ∀ j, Port (A j)) (hw : Function.Injective w) :
    Function.Injective (router C w P) := by
  intro x y h
  have he : syndrome C P x = syndrome C P y := congrArg Prod.fst h
  have hd : ∀ j, digit C w j (x j) = digit C w j (y j) :=
    fun j => congrFun (congrArg Prod.snd h) j
  exact funext fun i => lower_unique C w P hw he (fun _ => True)
    (fun _ _ _ _ => trivial) (fun j _ => hd j) i trivial

variable [∀ j, Fintype (A j)]

theorem card_alphabet :
    Fintype.card ((j : J) → A j) =
      Fintype.card ((j : J) → Digit C w j) * Fintype.card ((j : J) → kernelAt C w j) := by
  simp only [Fintype.card_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simpa only [Nat.card_eq_fintype_card] using
    (kernelAt C w j).card_eq_card_quotient_mul_card_addSubgroup

/-- Local existence and uniqueness for every character, not just syndromes
known to occur. -/
theorem router_bijective (P : ∀ j, Port (A j)) (hw : Function.Injective w) :
    Function.Bijective (router C w P) := by
  have hi := router_injective C w P hw
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi, le_antisymm (Fintype.card_le_of_injective _ hi) ?_⟩
  rw [Fintype.card_prod, AddChar.card_eq, card_alphabet C w, mul_comm (Fintype.card C)]
  exact Nat.mul_le_mul_left _ (Fintype.card_le_of_injective _ (offset_injective C w))

theorem card_digits (P : ∀ j, Port (A j)) (hw : Function.Injective w) :
    Fintype.card ((j : J) → A j) =
      Fintype.card C * Fintype.card ((j : J) → Digit C w j) := by
  have h := (Fintype.bijective_iff_injective_and_card _).mp (router_bijective C w P hw)
  simpa only [Fintype.card_prod, AddChar.card_eq] using h.2

theorem card_kernels (P : ∀ j, Port (A j)) (hw : Function.Injective w) :
    Fintype.card C = ∏ j, Fintype.card (kernelAt C w j) := by
  have h := (card_digits C w P hw).symm.trans (card_alphabet C w)
  rw [mul_comm (Fintype.card C), Fintype.card_pi (α := fun j => ↥(kernelAt C w j))] at h
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h

omit [Fintype J] in
theorem card_digit_mul_kernel (j : J) :
    Fintype.card (Digit C w j) * Fintype.card (kernelAt C w j) = Fintype.card (A j) := by
  simpa only [Nat.card_eq_fintype_card] using
    (kernelAt C w j).card_eq_card_quotient_mul_card_addSubgroup.symm

end PhasePrices.Grid
