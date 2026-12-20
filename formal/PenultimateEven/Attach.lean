import PenultimateEven.Center
import PenultimateEven.Seven

/-! A labeling of seven internal vertices. Each other vertex is low
with a unique neighbor in the window. Moving all such attachments
to any specified internal vertex preserves the projected graph. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace PenultimateEven
open Seven

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

structure Window (P : Graph ι → Prop) (f : V → ι) (G : State) (g : Graph ι) : Prop where
  inj : Function.Injective f
  mem : P g
  edge : ∀ i j, f j ∈ g (f i) ↔ G i j = true
  outer : ∀ x, x ∉ Set.range f → (g x).card = 3 ∧ ∃ u, ∀ j, f j ∈ g x ↔ j = u

def Occurs (P : Graph ι → Prop) (G : State) : Prop :=
  ∃ f g, Window P f G g

def AllAt (g : Graph ι) (f : V → ι) (i : V) : Prop :=
  ∀ x, x ∉ Set.range f → f i ∈ g x

variable {a : ι → ℕ} {P : Graph ι → Prop} {g y : Graph ι} {G : State}
variable {f : V → ι} {i j k : V} {x : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem outside_ne (hx : x ∉ Set.range f) (i : V) : x ≠ f i :=
  fun e => hx ⟨i,e.symm⟩

theorem Window.redirect (W : Window P f G g) (R : Four a P) (hx : x ∉ Set.range f)
    (hm : f i ∉ g x) : ∃ y, Window P f G y ∧ (g (f i)).card < (y (f i)).card := by
  obtain ⟨low,u,attached⟩ := W.outer x hx
  obtain ⟨z,b,hz,ex⟩ := R.move W.mem low (outside_ne hx i) hm
  have hb : b ∈ Set.range f := by
    by_contra hn
    have := (W.outer b hn).1
    have := R.removed W.mem hz ex
    omega
  obtain ⟨k,rfl⟩ := hb
  have eku := (attached k).mp ex.remove
  refine ⟨z,⟨W.inj,hz,?_,?_⟩,?_⟩
  · intro j l
    have ne := (outside_ne hx l).symm
    rw [← W.edge]
    by_cases eq : f j = f i
    · rw [eq,ex.at_target,mem_insert]
      simp [ne]
    by_cases eq' : f j = f k
    · rw [eq',ex.at_old,mem_erase]
      simp [ne]
    rw [ex.away _ (outside_ne hx j).symm eq eq']
  · intro t ht
    by_cases htx : t = x
    · subst t
      have neq : x ≠ f i := outside_ne hx i
      refine ⟨R.keep W.mem hz ex hm low neq,i,?_⟩
      intro l
      rw [ex.at_source,mem_insert,mem_erase,attached, W.inj.eq_iff, ← eku]
      simp [W.inj.eq_iff]
    rw [ex.away _ htx (outside_ne ht i) (outside_ne ht k)]
    exact W.outer t ht
  have miss : x ∉ g (f i) := fun h => hm (R.rules.symm W.mem _ _ h)
  rw [ex.at_target,card_insert_of_notMem miss]
  omega

theorem Window.adjust (W : Window P f G g) (R : Four a P) (i : V) :
    ∃ y, Window P f G y ∧ AllAt y f i := by
  obtain ⟨z,hz,maxim⟩ :=
    maximize (Window P f G) (fun y => (y (f i)).card) ⟨g,W⟩
  refine ⟨z,hz,?_⟩
  intro x hx
  by_contra hm
  obtain ⟨y,hy,inc⟩ := hz.redirect R hx hm
  exact (not_lt_of_ge (maxim y hy)) inc

theorem Window.internal (W : Window P f G g) (R : Four a P)
    (A : AllAt g f j) (hne : i ≠ j) (hx : x ∈ g (f i)) : x ∈ Set.range f := by
  by_contra hn
  obtain ⟨_,u,h⟩ := W.outer x hn
  have hi := (h i).mp (R.rules.symm W.mem _ _ hx)
  have hj := (h j).mp (A x hn)
  exact hne (hi.trans hj.symm)

theorem Window.count (W : Window P f G g) (R : Four a P)
    (A : AllAt g f j) (hne : i ≠ j) : (g (f i)).card = Seven.degree G i := by
  have eq : g (f i) = (univ.filter fun k => G i k = true).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨l,rfl⟩ := W.internal R A hne hx
      exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,(W.edge i l).mp hx⟩,rfl⟩
    intro hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    exact (W.edge i l).mpr (mem_filter.mp hl).2
  rw [eq,card_image_of_injective _ W.inj]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem Window.numbering (W : Window P f G g) (π : V ≃ V) :
    Window P (fun i => f (π i)) (fun i j => G (π i) (π j)) g := by
  refine ⟨W.inj.comp π.injective,W.mem,fun i j => W.edge _ _,?_⟩
  intro x hx
  have hn : x ∉ Set.range f := by
    rintro ⟨i,rfl⟩
    exact hx ⟨π.symm i, by simp⟩
  obtain ⟨h,u,attached⟩ := W.outer x hn
  refine ⟨h,π.symm u,?_⟩
  intro i
  rw [attached]
  exact π.apply_eq_iff_eq_symm_apply

end PenultimateEven
