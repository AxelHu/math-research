import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Prefixes of a locally finite tree

Index zero is the first tested generation after the chosen root. A coordinate is
the label of a vertex at its generation. Different siblings can have equal prices.
The ambient path space contains arbitrary sequences of labels. A wall stores the
compact subset of actual infinite paths and the upper parameter bound at each label.
-/

namespace FiniteContacts

open Set

abbrev Ray := ℕ → ℕ

/-- Sequences of allowed vertices joined by allowed edges. -/
def paths (level : ℕ → Set ℕ) (edge : ℕ → ℕ → ℕ → Prop) : Set Ray :=
  {x | (∀ i, x i ∈ level i) ∧ ∀ i, edge i (x i) (x (i + 1))}

/-- Finite levels suffice. No common bound on the numbers of children is used. -/
theorem paths_compact {level : ℕ → Set ℕ} (h : ∀ i, (level i).Finite)
    (edge : ℕ → ℕ → ℕ → Prop) : IsCompact (paths level edge) := by
  have hv : IsCompact {x : Ray | ∀ i, x i ∈ level i} :=
    isCompact_pi_infinite fun i => (h i).isCompact
  have he : IsClosed {x : Ray | ∀ i, edge i (x i) (x (i + 1))} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    have hc : Continuous (fun x : Ray => (x i, x (i + 1))) :=
      (continuous_apply i).prodMk (continuous_apply (i + 1))
    exact (isClosed_discrete {p : ℕ × ℕ | edge i p.1 p.2}).preimage hc
  exact hv.inter_right he

/-- Equality of the entire prefix, including generation n. -/
def Same (n : ℕ) (x y : Ray) : Prop := ∀ i ≤ n, x i = y i

namespace Same

variable {m n : ℕ} {x y z : Ray}

theorem refl (n : ℕ) (x : Ray) : Same n x x := fun _ _ => rfl

theorem symm (h : Same n x y) : Same n y x := fun i hi => (h i hi).symm

theorem trans (h : Same n x y) (g : Same n y z) : Same n x z :=
  fun i hi => (h i hi).trans (g i hi)

theorem shorten (h : Same n x y) (hm : m ≤ n) : Same m x y :=
  fun i hi => h i (hi.trans hm)

end Same

/-- A cylinder in the ambient path space, with no viability test. -/
def cylinder (n : ℕ) (x : Ray) : Set Ray := {y | Same n x y}

theorem cylinder_open (n : ℕ) (x : Ray) : IsOpen (cylinder n x) := by
  have h : cylinder n x = ⋂ i ∈ Finset.range (n + 1), {y : Ray | x i = y i} := by
    ext y
    simp only [cylinder, mem_setOf_eq, Same, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [h]
  refine isOpen_biInter_finset fun i _ => ?_
  exact (isOpen_discrete {k : ℕ | x i = k}).preimage (continuous_apply i)

theorem Same.cylinder_eq {n : ℕ} {x y : Ray} (h : Same n x y) :
    cylinder n x = cylinder n y := by
  ext z
  exact ⟨fun g => h.symm.trans g, fun g => h.trans g⟩

/-- A fixed tree and the parameter ceilings on its vertices. -/
structure Wall where
  rays : Set Ray
  compact_rays : IsCompact rays
  alpha : ℕ → ℕ → ℝ

namespace Wall

variable (W : Wall)

/-- The affine barrier constraint at generation i is c ≤ price x i. -/
def price (x : Ray) (i : ℕ) : ℝ := W.alpha i (x i)

/-- All constraints on an actual ray, from the first tested generation. -/
def Legal (c : ℝ) (x : Ray) : Prop := x ∈ W.rays ∧ ∀ i, c ≤ W.price x i

/-- Only the constraints strictly after n. -/
def Tail (c : ℝ) (n : ℕ) (x : Ray) : Prop := ∀ i > n, c ≤ W.price x i

def StrictTail (c : ℝ) (n : ℕ) (x : Ray) : Prop := ∀ i > n, c < W.price x i

/-- Explicit maximality and attainment, independent of any supremum convention. -/
def Optimal (c : ℝ) : Prop :=
  (∃ x, W.Legal c x) ∧ ∀ r x, W.Legal r x → r ≤ c

/-- The parameter ceiling of a finite prefix. -/
noncomputable def ceiling (n : ℕ) (x : Ray) : ℝ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (W.price x)

variable {W} {x y : Ray} {c r : ℝ} {i n : ℕ}

theorem price_eq (W : Wall) (h : Same n x y) (hi : i ≤ n) :
    W.price x i = W.price y i := congrArg (W.alpha i) (h i hi)

theorem legal_compact (W : Wall) (c : ℝ) : IsCompact {x | W.Legal c x} := by
  have h : IsClosed {x : Ray | ∀ i, c ≤ W.price x i} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    have hi : Continuous (fun x : Ray => x i) := continuous_apply i
    exact (isClosed_discrete {k : ℕ | c ≤ W.alpha i k}).preimage hi
  exact W.compact_rays.inter_right h

theorem ceiling_attained (W : Wall) (n : ℕ) (x : Ray) :
    ∃ i ≤ n, W.ceiling n x = W.price x i := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_add_one (n := n)) (W.price x)
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), h⟩

theorem ceiling_le (W : Wall) (x : Ray) (hi : i ≤ n) :
    W.ceiling n x ≤ W.price x i :=
  Finset.inf'_le (W.price x) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))

theorem le_ceiling (h : ∀ i ≤ n, c ≤ W.price x i) : c ≤ W.ceiling n x := by
  obtain ⟨i, hi, e⟩ := W.ceiling_attained n x
  exact (h i hi).trans_eq e.symm

theorem lt_ceiling (h : ∀ i ≤ n, c < W.price x i) : c < W.ceiling n x := by
  obtain ⟨i, hi, e⟩ := W.ceiling_attained n x
  exact (h i hi).trans_eq e.symm

theorem ceiling_same (W : Wall) (h : Same n x y) : W.ceiling n x = W.ceiling n y := by
  apply le_antisymm
  · exact le_ceiling fun i hi => (W.ceiling_le x hi).trans_eq (W.price_eq h hi)
  · exact le_ceiling fun i hi => (W.ceiling_le y hi).trans_eq (W.price_eq h.symm hi)

theorem Legal.le_ceiling (h : W.Legal c x) (n : ℕ) : c ≤ W.ceiling n x :=
  Wall.le_ceiling fun i _ => h.2 i

theorem Legal.lower (h : W.Legal c x) (hr : r ≤ c) : W.Legal r x :=
  ⟨h.1, fun i => hr.trans (h.2 i)⟩

theorem Legal.tail (h : W.Legal c x) (n : ℕ) : W.Tail c n x := fun i _ => h.2 i

/-- A replacement continuation can use a different ray with the same prefix. -/
theorem splice (hy : y ∈ W.rays) (h : Same n x y) (hp : c ≤ W.ceiling n x)
    (ht : W.Tail c n y) : W.Legal c y := by
  refine ⟨hy, fun i => ?_⟩
  rcases le_or_gt i n with hi | hi
  · exact (hp.trans (W.ceiling_le x hi)).trans_eq (W.price_eq h hi)
  · exact ht i hi

theorem Optimal.unique (hc : W.Optimal c) (hr : W.Optimal r) : c = r := by
  obtain ⟨x, hx⟩ := hc.1
  obtain ⟨y, hy⟩ := hr.1
  exact le_antisymm (hr.2 c x hx) (hc.2 r y hy)

end Wall
end FiniteContacts
