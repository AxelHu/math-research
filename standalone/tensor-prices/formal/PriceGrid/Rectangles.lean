module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A rectangle decomposition without linearity of the labels

The set of feasible pairs is indexed by W. Whenever three corners of a
rectangle are present, the fourth is present. Consequently rows with a
common neighbor have exactly the same set of neighbors. The states are
these nonempty sets, excluding the identically zero rows and columns.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {W R B D E : Type} (r : W → R) (c : W → B)

/-- The two labels recover the word, and every three-corner configuration
extends to a fourth corner. Neither alphabet must be exhausted. -/
structure Rectangular : Prop where
  joint : ∀ x y, r x = r y → c x = c y → x = y
  paste : ∀ x y z, r x = r y → c y = c z → ∃ t, r t = r z ∧ c t = c x

namespace Rectangular

def adjacent (a : R) (b : B) : Prop := ∃ x, r x = a ∧ c x = b

def neighbors (x : W) : Set B := {b | adjacent r c (r x) b}

abbrev States := Set.range (neighbors r c)

def state (x : W) : States r c := ⟨_, x, rfl⟩

def rep (i : States r c) : W := i.property.choose

@[simp] theorem state_rep (i : States r c) : state r c (rep r c i) = i :=
  Subtype.ext i.property.choose_spec

variable {r c} (h : Rectangular r c)

theorem state_of_row {x y : W} (he : r x = r y) : state r c x = state r c y := by
  apply Subtype.ext
  change neighbors r c x = neighbors r c y
  unfold neighbors
  rw [he]

include h in
theorem state_of_column {x y : W} (he : c x = c y) : state r c x = state r c y := by
  apply Subtype.ext
  ext b
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact h.paste z x y hz he
  · rintro ⟨z,hz,rfl⟩
    exact h.paste z y x hz he.symm

include h in
theorem compatible (x y : W) :
    adjacent r c (r x) (c y) ↔ state r c x = state r c y := by
  constructor
  · rintro ⟨z,hx,hy⟩
    exact (state_of_row hx.symm).trans (h.state_of_column hy)
  · intro he
    have hm : c y ∈ (state r c y).val := ⟨y,rfl,rfl⟩
    rw [← he] at hm
    exact hm

/-- The column label can be compressed to E. Each row has exactly
one neighbor at each value of the independent coordinate D. -/
structure Reads (r : W → R) (c : W → B) (d : W → D) (b : W → E) : Prop where
  full : Function.Surjective b
  same : ∀ x y, b x = b y ↔ c x = c y
  free : ∀ x t, ∃! y, r y = r x ∧ d y = t

variable {d : W → D} {b : W → E}

include h in
theorem count (q : Reads r c d b) : Nat.card (States r c) * Nat.card D = Nat.card E := by
  let fill (i : States r c) (t : D) := (q.free (rep r c i) t).exists.choose
  have hf (i : States r c) (t : D) :
      r (fill i t) = r (rep r c i) ∧ d (fill i t) = t :=
    (q.free (rep r c i) t).exists.choose_spec
  have hs (i : States r c) (t : D) : state r c (fill i t) = i :=
    (state_of_row (hf i t).1).trans (state_rep r c i)
  let f : States r c × D → E := fun x => b (fill x.1 x.2)
  have he : Function.Bijective f := by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ hab
      have hc := (q.same (fill i u) (fill j v)).mp hab
      have hij : i = j := (hs i u).symm.trans ((h.state_of_column hc).trans (hs j v))
      subst j
      have hw := h.joint _ _ ((hf i u).1.trans (hf i v).1.symm) hc
      rw [← (hf i u).2, ← (hf i v).2, hw]
    · intro e
      obtain ⟨y,rfl⟩ := q.full e
      let i := state r c y
      obtain ⟨x,hx,hxy⟩ := (h.compatible (rep r c i) y).mpr (state_rep r c i)
      refine ⟨(i,d x), (q.same (fill i (d x)) y).mpr ?_⟩
      rw [(q.free (rep r c i) (d x)).unique (hf i (d x)) ⟨hx,rfl⟩, hxy]
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ he)

include h in
theorem count_words (q : Reads r c d b) :
    Nat.card (States r c) * Nat.card W = Nat.card (Set.range r) * Nat.card E := by
  let f : W → Set.range r × D := fun x => (⟨_,x,rfl⟩,d x)
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact (q.free y (d y)).unique
        ⟨congrArg Subtype.val (congrArg Prod.fst he),congrArg Prod.snd he⟩ ⟨rfl,rfl⟩
    · rintro ⟨⟨_,x,rfl⟩,u⟩
      obtain ⟨y,hy,_⟩ := q.free x u
      exact ⟨y,Prod.ext (Subtype.ext hy.1) hy.2⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_prod, ← h.count q]
  exact mul_left_comm _ _ _

variable {K : Type} [Field K] [Finite W] [Finite B] (M : Matrix R B K)

/-- The support condition includes zero rows or columns outside the images. -/
def HasSupport (r : W → R) (c : W → B) (M : Matrix R B K) : Prop :=
  ∀ a b, M a b ≠ 0 ↔ adjacent r c a b

include h in
theorem rank_lower (hm : HasSupport r c M) : Nat.card (States r c) ≤ M.rank := by
  let _ := Fintype.ofFinite (States r c)
  let x := fun i => r (rep r c i)
  let y := fun i => c (rep r c i)
  let f := fun i => M (x i) (y i)
  have hn (i) : f i ≠ 0 := (hm _ _).mpr ⟨rep r c i,rfl,rfl⟩
  have he : M.submatrix x y = Matrix.diagonal f := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply]
    split
    next h => subst j; rfl
    next hij =>
      by_contra hp
      have hs := (h.compatible (rep r c i) (rep r c j)).mp ((hm _ _).mp hp)
      exact hij (by simpa using hs)
  have hl := M.rank_submatrix_le x y
  rw [he, Matrix.rank_diagonal] at hl
  let e : States r c ≃ {i // f i ≠ 0} :=
    ⟨fun i => ⟨i, hn i⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e]
  exact hl

include h in
theorem rank_upper (hm : HasSupport r c M) (f : R → K) (g : B → K)
    (hon : ∀ x, M (r x) (c x) = f (r x) * g (c x)) : M.rank ≤ Nat.card (States r c) := by
  let _ := Fintype.ofFinite (States r c)
  let p := fun a i => adjacent r c a (c (rep r c i))
  let q := fun i b => adjacent r c (r (rep r c i)) b
  let L := Matrix.of fun a i => if p a i then f a else 0
  let R' := Matrix.of fun i b => if q i b then g b else 0
  have he : M = L * R' := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases hab : adjacent r c a b
    · obtain ⟨x,rfl,rfl⟩ := hab
      have ep (i) : p (r x) i ↔ state r c x = i := by
        unfold p
        rw [h.compatible, state_rep]
      have eq (i) : q i (c x) ↔ i = state r c x := by
        unfold q
        rw [h.compatible, state_rep]
      simp [L,R',ep,eq,hon]
    · rw [not_not.mp (mt (hm a b).mp hab)]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hp : p a i
      · have hq : ¬ q i b := by
          rintro ⟨x,hx,hb⟩
          obtain ⟨z,ha,hz⟩ := hp
          obtain ⟨t,ht,hc⟩ := h.paste x (rep r c i) z hx hz.symm
          exact hab ⟨t,ht.trans ha,hc.trans hb⟩
        simp [R',hq]
      simp [L,hp]
  rw [he, Nat.card_eq_fintype_card]
  exact (Matrix.rank_mul_le_left L R').trans L.rank_le_card_width

include h in
theorem rank_exact (hm : HasSupport r c M) (f : R → K) (g : B → K)
    (hon : ∀ x, M (r x) (c x) = f (r x) * g (c x)) : M.rank = Nat.card (States r c) :=
  le_antisymm (h.rank_upper M hm f g hon) (h.rank_lower M hm)

end Rectangular
end PhasePrices.Grid
