module

public import PriceGrid.Width

/-!
# The cut-by-cut identity

On a high set S the ordered innovations parametrize the projected
code. In the opposite direction they parametrize the other side.
This proves a threshold version of the boundary identity without any
integration or generic-position hypothesis on the grid sites.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid

open scoped Classical
open Real

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (C : AddSubgroup ((j : J) → A j)) (w : J → ℝ)

def projected (s : J → Prop) : Set ((i : Subtype s) → A i.val) :=
  Set.range fun c : C => fun i => c.val i.val

def report (s : J → Prop) (x : projected C s) (i : Subtype s) :
    kernelAt C w i.val := offset C w i.val (x.val i)

variable [Fintype J] [∀ j, Fintype (A j)] (P : ∀ j, Port (A j))

include P in
/-- Every tuple of innovations occurs in exactly one original word. -/
theorem offset_bijective (hw : Function.Injective w) :
    Function.Bijective (fun x : C => fun j => offset C w j (x.val j)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨offset_injective C w, (card_kernels C w P hw).trans Fintype.card_pi.symm⟩

include P in
theorem report_bijective (hw : Function.Injective w) (s : J → Prop)
    (hs : ∀ i j, s i → w i < w j → s j) : Function.Bijective (report C w s) := by
  constructor
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ he
    apply Subtype.ext
    change (fun i : Subtype s => x.val i.val) = (fun i : Subtype s => y.val i.val)
    by_contra hn
    have hd : ∃ i : Subtype s, x.val i.val ≠ y.val i.val := by
      by_contra! hz
      exact hn (funext hz)
    let a := Finset.univ.filter fun i : Subtype s => x.val i.val ≠ y.val i.val
    obtain ⟨i,hi,hm⟩ := a.exists_max_image (fun i => w i.val)
      (by simpa [a, Finset.Nonempty] using hd)
    apply (Finset.mem_filter.mp hi).2
    refine digit_offset_unique C w i.val (digit_eq_of_above C w i.val x y ?_) (congrFun he i)
    intro j hj
    by_contra h
    exact hj.not_ge (hm ⟨j, hs _ _ i.property hj⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro d
    let v : (i : J) → kernelAt C w i := fun i => if h : s i then d ⟨i,h⟩ else 0
    obtain ⟨x,hx⟩ := (offset_bijective C w P hw).surjective v
    refine ⟨⟨_,x,rfl⟩, ?_⟩
    funext i
    change offset C w i.val (x.val i.val) = d i
    exact (congrFun hx i.val).trans (by simp [v, i.property])

include P in
theorem log_card_projected (hw : Function.Injective w) (s : J → Prop)
    (hs : ∀ i j, s i → w i < w j → s j) :
    log (Nat.card (projected C s)) = ∑ i : Subtype s, gain C w i.val := by
  rw [Nat.card_congr (Equiv.ofBijective _ (report_bijective C w P hw s hs)),
    Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · rfl
  · exact fun _ _ => Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

/-- The logarithmic size of the common state at a cut. -/
def cut (s : J → Prop) : ℝ :=
  log (Nat.card (projected C s)) +
    log (Nat.card (projected C (fun i => ¬s i))) - log (Fintype.card C)

include P in
theorem cut_eq (hw : Function.Injective w) (s : J → Prop)
    (hs : ∀ i j, s i → w i < w j → s j) :
    cut C s = ∑ i : Subtype s, (gain C w i.val - gain C (-w) i.val) := by
  have hn : ∀ i j, ¬s i → (-w) i < (-w) j → ¬s j := by
    intro i j hi hlt hj
    exact hi (hs _ _ hj (neg_lt_neg_iff.mp hlt))
  rw [cut, log_card_projected C w P hw s hs,
    log_card_projected C (-w) P (injective_neg w hw) _ hn,
    ← sum_gain C (-w) P (injective_neg w hw),
    ← Fintype.sum_subtype_add_sum_subtype s (gain C (-w)), Finset.sum_sub_distrib]
  convert add_sub_add_right_eq_sub (∑ i : Subtype s, gain C w i.val)
    (∑ i : Subtype s, gain C (-w) i.val)
    (∑ i : {i // ¬s i}, gain C (-w) i.val) using 4
  congr 2
  apply Subsingleton.elim

variable [Fintype O] [Fintype Z] (g : Layout J O Z) (s : Z → Prop)
def highFree := ∑ j, ∑ z : Outer g j, if s z.val then freeSize C w j else 0

include P in
/-- First count all slots of high checks, and subtract internal slots. -/
theorem highFree_eq (hw : Function.Injective w) :
    highFree C w g s =
      (∑ z : Z, if s z then log (alphabetIndex C) else 0) -
      ∑ o : O, ∑ j : J, if s (g j o) then freeSize C w j else 0 := by
  have he (j : J) := outer_sum g j (fun z => if s z then freeSize C w j else 0)
  unfold highFree
  simp only [he, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := O))]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : s z <;> simp [h, sum_freeSize C w P hw]

include P in
/-- A threshold sees exactly the sum of the original cut contributions.
No hypothesis is made on whether the checks have the same height. -/
theorem boundary_cut_of_high (hw : Function.Injective w)
    (hg : ∀ o i j, s (g i o) → w i < w j → s (g j o)) :
    highFree C w g s -
      highFree C (-w) g s =
    ∑ o : O, cut C (fun j => s (g j o)) := by
  rw [highFree_eq C w P g _ hw, highFree_eq C (-w) P g _ (injective_neg w hw),
    sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  let b := fun j => s (g j o)
  have hb : ∀ i j, b i → w i < w j → b j := hg o
  rw [cut_eq C w P hw b hb, ← Finset.sum_sub_distrib]
  have aux : (∑ j, ((if b j then freeSize C (-w) j else 0) -
      (if b j then freeSize C w j else 0))) =
      ∑ j, if b j then gain C w j - gain C (-w) j else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : b i <;> simp [hi, freeSize_eq]
  refine aux.trans ?_
  have equiv := Fintype.sum_subtype_add_sum_subtype b
    (fun i => if b i then gain C w i - gain C (-w) i else 0)
  rw [← equiv]
  have he : ∀ i : {i // ¬b i}, ¬ b i.val := fun i => i.property
  simp only [he, Subtype.property, ite_true, ite_false, Finset.sum_const_zero, add_zero]

include P in
theorem boundary_cut (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) (t : ℝ) :
    highFree C w g (fun z => t < height z) -
      highFree C (-w) g (fun z => t < height z) =
    ∑ o : O, cut C (fun j => t < height (g j o)) :=
  boundary_cut_of_high C w P g _ hw fun o i j hi hij => hi.trans (hg o j i hij)

end PhasePrices.Grid
