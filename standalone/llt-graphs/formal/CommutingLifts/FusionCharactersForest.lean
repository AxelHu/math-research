module
public import CommutingLifts.FusionCharactersCosts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Directed forests by a cut condition and contraction of a nonroot
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Forest

variable {V : Type*}

/-- A marks vertices that are not roots. A trap is closed under the
successor map and contains no root. -/
def Trap (A : V → Prop) (f : V → V) (S : V → Prop) : Prop :=
  ∀ i, S i → A i ∧ S (f i)

/-- For a finite vertex set absence of nonempty traps means every
vertex reaches a root. Values of f at roots are ignored. -/
def Good (A : V → Prop) (f : V → V) : Prop :=
  ∀ S, Trap A f S → ∀ i, ¬S i

theorem Good.exit {A : V → Prop} {f : V → V} (h : Good A f)
    {S : V → Prop} (u : ∀ i, S i → A i) (z : V) (hz : S z) :
    ∃ i, S i ∧ ¬S (f i) := by
  by_contra he
  refine h S ?_ z hz
  intro i hi
  exact ⟨u i hi, Classical.byContradiction fun b => he ⟨i,hi,b⟩⟩

theorem Good.not_loop {A : V → Prop} {f : V → V} (h : Good A f)
    {i : V} (hi : A i) : f i ≠ i := by
  intro eq
  exact h (fun j => j = i) (by rintro _ rfl; exact ⟨hi,eq⟩) i rfl

variable {ι : Type*} {A : ι → Prop} {F : Option ι → Option ι}

/-- Insert one new nonroot at none. -/
def more (A : ι → Prop) : Option ι → Prop
  | none => True
  | some i => A i

def direct (F : Option ι → Option ι) (t : ι) (i : ι) : ι :=
  (F (some i)).getD t

theorem Good.new_exit (h : Good (more A) F) {S : ι → Prop}
    (a : ∀ i, S i → A i) (b : ∀ i j, S i → F (some i) = some j → S j)
    (z : ι) (hz : S z) : ∃ i, S i ∧ F (some i) = none := by
  by_contra he
  let U : Option ι → Prop := fun i => ∃ j, i = some j ∧ S j
  refine h U ?_ (some z) ⟨z,rfl,hz⟩
  rintro _ ⟨i,rfl,hi⟩
  refine ⟨a i hi, ?_⟩
  cases v : F (some i) with
  | none => exact False.elim (he ⟨i,hi,v⟩)
  | some j => exact ⟨j,rfl,b i j hi v⟩

theorem Good.avoid (h : Good (more A) F) {S : ι → Prop}
    (a : ∀ i, S i → A i) (b : ∀ i j, S i → F (some i) = some j → S j)
    {u : ι} (hu : F none = some u) : ¬S u := by
  intro bad
  let U : Option ι → Prop := fun i => ∀ j, i = some j → S j
  apply h U _ none (by simp [U])
  rintro (_|i) hi
  · exact ⟨trivial, by simpa [hu,U]⟩
  · have hs := hi i rfl
    exact ⟨a i hs, fun j hj => b i j hs hj⟩

theorem Good.trap_direct (h : Good (more A) F) (t : ι)
    {S : ι → Prop} (bad : Trap A (direct F t) S) {z : ι} (hz : S z) : S t := by
  obtain ⟨i,hi,he⟩ := h.new_exit (fun i ha => (bad i ha).1) (by
    intro i j hs h'
    simpa [direct, h'] using (bad i hs).2) z hz
  simpa [direct,he] using (bad i hi).2

/-- Redirect at most one predecessor to u, all others to t. -/
def reroute (F : Option ι → Option ι) (t u a : ι) (i : ι) :=
  if i = a then u else direct F t i

theorem Good.reroute_one (h : Good (more A) F) {u : ι} (hu : F none = some u)
    (t : ι) : Good A (direct F t) ∨
      ∃ a, A a ∧ F (some a) = none ∧ Good A (reroute F t u a) := by
  by_cases g : Good A (direct F t)
  · exact Or.inl g
  right
  let C := fun i => ∀ S, Trap A (direct F t) S → S t → S i
  have ct : C t := fun _ _ hh => hh
  have hc : Trap A (direct F t) C := by
    intro i hi
    refine ⟨?_, fun S k ht => (k i (hi S k ht)).2⟩
    by_contra no
    apply g
    exact fun S k z hz => no (k i (hi S k (h.trap_direct t k hz))).1
  obtain ⟨a,ha,he⟩ := h.new_exit (fun i hi => (hc i hi).1) (by
    intro i j hi e
    simpa [direct,e] using (hc i hi).2) t ct
  refine ⟨a,(hc a ha).1,he,?_⟩
  intro S hs z hz
  have away : ¬S u := h.avoid (fun i hi => (hs i hi).1) (by
    intro i j hi e
    have ne : i ≠ a := by rintro rfl; simp [he] at e
    simpa [reroute, ne, direct, e] using (hs i hi).2) hu
  have na : ¬S a := by
    intro hh
    exact away (by simpa [reroute] using (hs a hh).2)
  have old : Trap A (direct F t) S := by
    intro i hi
    have ne : i ≠ a := by rintro rfl; exact na hi
    simpa [reroute, ne] using hs i hi
  exact na (ha S old (h.trap_direct t old hz))

end Forest

end FusionCharacters

end
end CommutingLifts
