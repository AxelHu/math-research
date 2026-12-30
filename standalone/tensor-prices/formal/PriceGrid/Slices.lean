module

public import PriceGrid.Cuts
public import PriceGrid.Sweep

/-!
# Partial observations

At an upward-closed set of check cells all the check inputs are fixed by
the local boundary digits on that side alone. This remains true for a
strict refinement of a physical order with ties.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (g : Layout J O Z) (s : Z → Prop)

abbrev Slice (A : J → Type) := (j : J) → {z : Outer g j // s z.val} → A j

def restrict {B : J → Type} (x : Boundary g B) : Slice g s B :=
  fun j z => x j z.val

def halves (B : J → Type) :
    Boundary g B ≃ Slice g s B × Slice g (fun z => ¬s z) B where
  toFun x := (restrict g s x, restrict g (fun z => ¬s z) x)
  invFun v j z := if h : s z.val then v.1 j ⟨z,h⟩ else v.2 j ⟨z,h⟩
  left_inv x := by
    funext j z
    by_cases h : s z.val <;> simp [h,restrict]
  right_inv v := by
    apply Prod.ext
    · funext j z
      simp [restrict,z.property]
    · funext j z
      simp [restrict,z.property]

variable (C : AddSubgroup ((j : J) → A j)) (w : J → ℝ)

/-- Closure only along the edges of individual original copies. -/
def High : Prop := ∀ o i j, s (g i o) → w i < w j → s (g j o)

theorem reverse_high (hs : High g s w) : High g (fun z => ¬s z) (-w) :=
  fun o i j hi hij hj => hi (hs o j i hj (neg_lt_neg_iff.mp hij))

theorem reverse_ordered {height : Z → ℝ} (hg : Ordered g w height) :
    Ordered g (-w) (-height) :=
  fun o i j hij => neg_lt_neg (hg o j i (neg_lt_neg_iff.mp hij))

variable [Fintype J] (P : ∀ j, Port (A j)) (h : Z → AddChar C ℂ)

abbrev Solution := {x : Frame g C // checks g C P x = h}

def view (x : Solution g C P h) : Slice g s A := restrict g s x.val.2

def seen (x : Solution g C P h) : Slice g s (Digit C w) :=
  restrict g s (boundaryDigits g C w x.val.2)

theorem seen_of_view {x y : Solution g C P h} (he : view g s C P h x = view g s C P h y) :
    seen g s C w P h x = seen g s C w P h y := by
  funext j z
  exact congrArg (digit C w j) (congrFun (congrFun he j) z)

variable [Fintype Z]

theorem rows_of_seen (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) (hs : High g s w)
    {x y : Solution g C P h} (he : seen g s C w P h x = seen g s C w P h y) :
    ∀ z, s z → readRow g C x.val z = readRow g C y.val z := by
  intro z
  induction z using (descends height).induction with
  | h z ih =>
    intro hz
    apply router_injective C w P hw
    refine Prod.ext (congrFun (x.property.trans y.property.symm) z) ?_
    change (fun j => digit C w j (readRow g C x.val z j)) =
      fun j => digit C w j (readRow g C y.val z j)
    funext j
    by_cases hj : z ∈ Set.range (g j)
    · obtain ⟨o,rfl⟩ := hj
      rw [readRow_inner, readRow_inner]
      refine digit_eq_of_above C w j (x.val.1 o) (y.val.1 o) fun i hi => ?_
      simpa only [readRow_inner] using
        congrFun (ih (g i o) (hg o i j hi) (hs o j i hz hi)) i
    · let v : Outer g j := ⟨z, hj⟩
      have hd := congrFun (congrFun he j) ⟨v,hz⟩
      change digit C w j (x.val.2 j v) = digit C w j (y.val.2 j v) at hd
      rwa [← readRow_outer, ← readRow_outer] at hd

theorem seen_iff (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) (hs : High g s w) (x y : Solution g C P h) :
    seen g s C w P h x = seen g s C w P h y ↔ view g s C P h x = view g s C P h y := by
  refine ⟨fun he => ?_, seen_of_view g s C w P h⟩
  funext j z
  have hh := congrFun (rows_of_seen g s C w P h hw hg hs he z.val.val z.property) j
  rw [readRow_outer,readRow_outer] at hh
  exact hh

variable [Fintype O] [∀ j, Fintype (A j)]

theorem seen_pair (hw : Function.Injective w) {height : Z → ℝ} (hg : Ordered g w height) :
    Function.Bijective (fun x : Solution g C P h =>
      (seen g s C w P h x, seen g (fun z => ¬s z) C w P h x)) := by
  let f := fun x : Solution g C P h => boundaryDigits g C w x.val.2
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (scan_injective g C w P hw hg
        (Prod.ext (x.property.trans y.property.symm) he))
    · intro d
      obtain ⟨x,hx,_⟩ := scan_unique g C w P hw hg h d
      exact ⟨⟨x,hx.1⟩,hx.2⟩
  exact (halves g s _).bijective.comp hf

theorem log_slice :
    Real.log (Nat.card (Slice g s (Digit C w))) = highFree C w g s := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z : Outer g j => s z.val)
      (fun z => if s z.val then freeSize C w j else 0)]
    have hn : ∀ z : {z : Outer g j // ¬s z.val}, ¬s z.val.val := fun z => z.property
    have hp : ∀ z : {z : Outer g j // s z.val}, s z.val.val := fun z => z.property
    simp only [hn, hp, ite_true, ite_false, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, freeSize]
  · exact fun _ _ => Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

end PhasePrices.Grid
