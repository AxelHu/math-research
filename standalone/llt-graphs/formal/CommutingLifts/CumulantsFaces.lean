module
public import CommutingLifts.CumulantsPrism
public import Mathlib.Data.List.Pairwise

/-!
# Chains, degeneracies and the order under a prism
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Chains

variable {P M : Type*} [AddCommGroup M] {R : Type*} [CommRing R] [Module R M]

/-- One term in a boundary is obtained by deleting one vertex. -/
inductive Omit : List P → List P → Prop where
  | first (a : P) (l : List P) : Omit (a :: l) l
  | later (a : P) {l t : List P} (h : Omit l t) : Omit (a :: l) (a :: t)

/-- One term of the prism uses the moved chain until the pivot and the
original chain from the pivot. -/
inductive Pivot (m : P → P) : List P → List P → Prop where
  | first (a : P) (l : List P) : Pivot m (a :: l) (m a :: a :: l)
  | later (a : P) {l t : List P} (h : Pivot m l t) : Pivot m (a :: l) (m a :: t)

variable {l t : List P} {m : P → P}

theorem Omit.shorter (h : Omit l t) : t.length + 1 = l.length := by
  induction h <;> simp_all

theorem Omit.sub (h : Omit l t) : t.Sublist l := by
  induction h with
  | first a l => exact (List.Sublist.refl l).cons a
  | later a _ ih => exact ih.cons_cons a

theorem delta_mem (S : Submodule R M) (f : List P → M)
    (h : ∀ t, Omit l t → f t ∈ S) : delta f l ∈ S := by
  induction l generalizing f with
  | nil => exact S.zero_mem
  | cons a l ih =>
    rw [delta]
    exact S.sub_mem (h _ (.first a l)) (ih (fun v => f (a :: v))
      (fun t ht => h _ (.later a ht)))

theorem delta_eq (f g : List P → M)
    (h : ∀ t, Omit l t → f t = g t) : delta f l = delta g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [delta, delta, h _ (.first a l)]
    exact congrArg (fun x => g l - x)
      (ih (fun v => f (a :: v)) (fun v => g (a :: v)) fun _ ht => h _ (.later a ht))

theorem delta_vanish (f : List P → M)
    (h : ∀ t, Omit l t → f t = 0) : delta f l = 0 :=
  (delta_eq f (fun _ => 0) h).trans (delta_zero l)

theorem Pivot.longer (h : Pivot m l t) : t.length = l.length + 1 := by
  induction h <;> simp_all

theorem Pivot.head {a : P} (h : Pivot m (a :: l) t) :
    ∃ u, t = m a :: u := by
  cases h <;> exact ⟨_, rfl⟩

theorem Pivot.belongs (h : Pivot m l t) (u : P) (hu : u ∈ t) :
    u ∈ l ∨ ∃ v ∈ l, m v = u := by
  induction h with
  | first a l =>
    rcases List.mem_cons.mp hu with he | he
    · exact Or.inr ⟨a, List.mem_cons_self, he.symm⟩
    · exact Or.inl he
  | later a h ih =>
    rcases List.mem_cons.mp hu with he | he
    · exact Or.inr ⟨a, List.mem_cons_self, he.symm⟩
    rcases ih he with e | ⟨v, hv, rfl⟩
    · exact Or.inl (List.mem_cons_of_mem _ e)
    · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, rfl⟩

theorem prism_mem (S : Submodule R M) (f : List P → M)
    (h : ∀ t, Pivot m l t → f t ∈ S) : prism m f l ∈ S := by
  induction l generalizing f with
  | nil => exact S.zero_mem
  | cons a l ih =>
    rw [prism]
    exact S.sub_mem (h _ (.first a l)) (ih (fun v => f (m a :: v))
      (fun t ht => h _ (.later a ht)))

theorem prism_vanish (f : List P → M)
    (h : ∀ t, Pivot m l t → f t = 0) : prism m f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [prism, h _ (.first a l), ih (fun v => f (m a :: v))
      (fun t ht => h _ (.later a ht)), sub_zero]

theorem delta_smul (r : R) (f : List P → M) (l : List P) :
    delta (fun u => r • f u) l = r • delta f l := by
  induction l generalizing f with
  | nil => simp [delta]
  | cons a l ih =>
    rw [delta, delta, smul_sub, ih (fun v => f (a :: v))]

theorem delta_add (f g : List P → M) (l : List P) :
    delta (fun u => f u + g u) l = delta f l + delta g l := by
  induction l generalizing f g with
  | nil => simp [delta]
  | cons a l ih =>
    simp only [delta]
    rw [ih (fun v => f (a :: v)) (fun v => g (a :: v))]
    abel


variable [PartialOrder P]

theorem Pivot.ordered (h : Pivot m l t) (hm : Monotone m) (hs : ∀ a, m a ≤ a)
    (hl : l.Pairwise (· ≤ ·)) : t.Pairwise (· ≤ ·) := by
  induction h with
  | first a l =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, hl⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact hs _
    · exact (hs a).trans ((List.pairwise_cons.mp hl).1 b h)
  | later a h ih =>
    obtain ⟨ha, hw⟩ := List.pairwise_cons.mp hl
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih hw⟩
    intro b hb
    rcases h.belongs b hb with h₁ | ⟨v, hv, rfl⟩
    · exact (hs a).trans (ha _ h₁)
    · exact hm (ha _ hv)

theorem Normal.strict {f : List P → M} (h : Normal f)
    (hl : l.Pairwise (· ≤ ·)) (hn : f l ≠ 0) : l.Pairwise (· < ·) := by
  induction l generalizing f with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨ha, hw⟩ := List.pairwise_cons.mp hl
    have htail := ih (h.head a) hw hn
    refine List.pairwise_cons.mpr ⟨?_, htail⟩
    intro b hb
    cases l with
    | nil => simp at hb
    | cons c t =>
      have hac : a < c := by
        refine lt_of_le_of_ne (ha _ List.mem_cons_self) ?_
        rintro rfl
        exact hn (h [] _ t)
      rcases List.mem_cons.mp hb with rfl | ht
      · exact hac
      · exact hac.trans ((List.pairwise_cons.mp htail).1 _ ht)


end Chains

end Cumulants

end
end CommutingLifts
