module

public import PriceGrid.Pasting

/-!
# Exact cut ranks of nonlinear boundary words

The flattening includes every letter tuple on both sides, even when some
rows or columns never occur. For arbitrary coefficients on the support
we prove a lower bound over any field. For products of local check weights
we prove equality. The proof never assumes the external set is a group.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J O Z K : Type} {A : J → Type} [∀ j, AddCommGroup (A j)] [Field K]
variable (g : Layout J O Z) (s : Z → Prop) (C : AddSubgroup ((j : J) → A j))
variable (w : J → ℝ) [Fintype J] (P : ∀ j, Port (A j)) (h : Z → AddChar C ℂ)

/-- Rows are low-side exterior letters. Columns are high-side exterior letters. -/
def flattening (f : Boundary g A → K) : Matrix (Slice g (fun z => ¬s z) A) (Slice g s A) K :=
  Matrix.of fun a b => f ((halves g s A).symm (b,a))

def Supported (f : Boundary g A → K) : Prop := ∀ y, f y ≠ 0 ↔ y ∈ external g C P h

omit [Field K] in
theorem entry (f : Boundary g A → K) (x : Solution g C P h) :
    flattening g s f (view g (fun z => ¬s z) C P h x) (view g s C P h x) = f x.val.2 :=
  congrArg f ((halves g s A).symm_apply_apply x.val.2)

theorem support_matrix (f : Boundary g A → K) (hf : Supported g C P h f) :
    Rectangular.HasSupport (view g (fun z => ¬s z) C P h) (view g s C P h)
       (flattening g s f) := by
  intro a b
  constructor
  · intro he
    obtain ⟨c,hc⟩ := (hf ((halves g s A).symm (b,a))).mp he
    have hh := (halves g s A).apply_symm_apply (b,a)
    exact ⟨⟨(c,_),hc⟩,congrArg Prod.snd hh,congrArg Prod.fst hh⟩
  · rintro ⟨x,rfl,rfl⟩
    rw [entry]
    exact (hf _).mpr ⟨x.val.1,x.property⟩

variable [Fintype Z] (hw : Function.Injective w) {height : Z → ℝ}
variable (hg : Ordered g w height) (hs : High g s w)

include hw hg hs in
/-- A local product on the high side is determined by the high
exterior letters, including all dependence on its internal inputs. -/
theorem product_on_side (v : Z → ((j : J) → A j) → K) :
    ∃ f : Slice g s A → K, ∀ x : Solution g C P h,
      f (view g s C P h x) = ∏ z : Subtype s, v z.val (readRow g C x.val z.val) := by
  let p := fun a => ∃ x, view g s C P h x = a
  refine ⟨fun a => if ha : p a then
      ∏ z : Subtype s, v z.val (readRow g C ha.choose.val z.val) else 0, ?_⟩
  intro x
  have hx : p (view g s C P h x) := ⟨x,rfl⟩
  dsimp only
  rw [dite_eq_left hx]
  refine Finset.prod_congr rfl fun z _ => ?_
  exact congrArg (v z.val) (rows_of_seen g s C w P h hw hg hs
    (seen_of_view g s C w P h hx.choose_spec) z.val z.property)

variable [Fintype O] [∀ j, Fintype (A j)]

include hw hg hs in
theorem rank_bound (f : Boundary g A → K) (hf : Supported g C P h f) :
    ∑ o : O, cut C (fun j => s (g j o)) ≤ Real.log (flattening g s f).rank := by
  rw [← classes_log g s C w P h hw hg hs]
  have hn : 0 < Nat.card (Slice g s (Digit C w)) := Nat.card_pos
  rw [← classes_card g s C w P h hw hg hs] at hn
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hn))
    (Nat.cast_le.mpr ((solution_rectangles g s C w P h hw hg hs).rank_lower _
      (support_matrix g s C P h f hf)))

include hw hg hs in
theorem rank_product_card (f : Boundary g A → K) (hf : Supported g C P h f)
    (v : Z → ((j : J) → A j) → K)
    (he : ∀ x : Solution g C P h, f x.val.2 = ∏ z, v z (readRow g C x.val z)) :
    (flattening g s f).rank = Nat.card (Classes g s C P h) := by
  obtain ⟨t,ht⟩ := product_on_side g s C w P h hw hg hs v
  obtain ⟨b,hb⟩ := product_on_side g (fun z => ¬s z) C (-w) P h (injective_neg _ hw)
    (reverse_ordered _ _ hg) (reverse_high _ _ _ hs) v
  have hr := (solution_rectangles g s C w P h hw hg hs).rank_exact _
    (support_matrix g s C P h f hf) b t
  apply hr
  intro x
  rw [entry,he,hb,ht,mul_comm]
  convert (Fintype.prod_subtype_mul_prod_subtype s
    (fun z => v z (readRow g C x.val z))).symm using 3
  congr 2
  apply Subsingleton.elim

include hw hg hs in
theorem rank_product (f : Boundary g A → K) (hf : Supported g C P h f)
    (v : Z → ((j : J) → A j) → K)
    (he : ∀ x : Solution g C P h, f x.val.2 = ∏ z, v z (readRow g C x.val z)) :
    Real.log (flattening g s f).rank = ∑ o : O, cut C (fun j => s (g j o)) := by
  rw [rank_product_card g s C w P h hw hg hs f hf v he, classes_log g s C w P h hw hg hs]

end PhasePrices.Grid
