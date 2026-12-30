module
public import CommutingLifts.ChromaticSliceSupport
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The first differential as a map of free integral modules
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

/-- The order orients each edge from lower to higher endpoint.
Only entries `G i j` with `i < j` are used. -/
abbrev Graph (V : Type*) := V → V → Prop

/-- The zero-edge source basis. -/
def Source (V : Type*) [Fintype V] (N r : ℕ) :=
  {a : V → ℕ // (∀ i, a i ≤ N+1) ∧ (∑ i, a i) + r = 2*N+1}

variable {V : Type*} [Fintype V] [LinearOrder V] {N r : ℕ} {G : Graph V}

/-- A one-edge basis vector. Its deficit at the contracted vertex
is `N - r - ∑ k, b k`, so it is not stored separately. -/
structure Target (G : Graph V) (N r : ℕ) where
  i : V
  j : V
  b : V → ℕ
  ordered : i < j
  edge : G i j
  left : b i = 0
  right : b j = 0
  weight : (∑ k, b k) + r ≤ N

/-- Copy of the exterior deficit vector with endpoint entries zeroed. -/
def cut (i j : V) (a : V → ℕ) : V → ℕ := fun l ↦ if l = i ∨ l = j then 0 else a l

omit [Fintype V] in
theorem cut_recover {i j : V} (hij : i ≠ j) (a : V → ℕ) :
    cut i j a + dot i (a i) + dot j (a j) = a := by
  ext l
  by_cases h : l = i
  · subst l; simp [cut, dot_ne hij]
  by_cases h' : l = j
  · subst l; simp [cut, dot_ne hij.symm]
  simp [cut, h, h', dot_ne h, dot_ne h']

theorem cut_weight {i j : V} (a : Source V N r)
    (h : i < j ∧ N < a.val i + a.val j) : (∑ k, cut i j a.val k) + r ≤ N := by
  have hsum := congrArg (fun f : V → ℕ ↦ ∑ k, f k) (cut_recover h.1.ne a.val)
  simp only [Pi.add_apply, sum_add_distrib, dot_total] at hsum
  have := a.property.2
  omega

/-- Form the output basis vector, in either orientation of the edge.
Bounds are tested here so that the formula also makes sense on
arbitrary arguments. -/
def edgeVector (G : Graph V) (N r : ℕ) (i j : V) (a : V → ℕ) :
    Target G N r →₀ ℤ :=
  if h : min i j < max i j ∧ G (min i j) (max i j) ∧ (∑ k, cut i j a k) + r ≤ N then
    Finsupp.single ⟨min i j, max i j, cut i j a, h.1, h.2.1,
      by rcases le_total i j with h' | h'
         · simp [min_eq_left h', cut]
         · simp [min_eq_right h', cut],
      by rcases le_total i j with h' | h'
         · simp [max_eq_right h', cut]
         · simp [max_eq_left h', cut], h.2.2⟩ 1
  else 0

theorem edgeVector_active {i j : V} (a : Source V N r)
    (h : i < j ∧ N < a.val i + a.val j) (e : G i j) :
    edgeVector G N r i j a.val =
      Finsupp.single (⟨i, j, cut i j a.val, h.1, e, by simp [cut], by simp [cut],
          cut_weight a h⟩ : Target G N r) 1 := by
  unfold edgeVector
  split
  · congr 2 <;> simp [min_eq_left h.1.le, max_eq_right h.1.le]
  · rename_i hn
    apply False.elim ∘ hn
    rw [min_eq_left h.1.le, max_eq_right h.1.le]
    exact ⟨h.1, e, cut_weight a h⟩

theorem edgeVector_flip (G : Graph V) (N r : ℕ) (i j : V) (a : V → ℕ) :
    edgeVector G N r i j a = edgeVector G N r j i a := by
  have he : cut i j a = cut j i a := by ext k; simp [cut, or_comm]
  unfold edgeVector
  split <;> split
  · congr 2 <;> simp [min_comm, max_comm]
  · rename_i h hn
    exact False.elim (hn (by rwa [min_comm, max_comm, ← he]))
  · rename_i hn h
    exact False.elim (hn (by rwa [min_comm, max_comm, he]))
  · rfl

theorem edgeVector_erase (G : Graph V) (N r : ℕ) (i j : V) (a : V → ℕ) (s t : ℕ) :
    edgeVector G N r i j (a + dot i s + dot j t) = edgeVector G N r i j a := by
  have he : cut i j (a + dot i s + dot j t) = cut i j a := by
    ext k
    by_cases h : k = i
    · simp [cut, h]
    by_cases h' : k = j
    · simp [cut, h']
    simp [cut, h, h', dot_ne h, dot_ne h']
  unfold edgeVector
  split <;> split
  · congr 2
  · rename_i h hn
    exact False.elim (hn (by rwa [← he]))
  · rename_i hn h
    exact False.elim (hn (by rwa [he]))
  · rfl

theorem edgeVector_target (e : Target G N r) :
    edgeVector G N r e.i e.j e.b = Finsupp.single e 1 := by
  have he : cut e.i e.j e.b = e.b := by
    ext l
    simp only [cut]
    split
    · rename_i h
      rcases h with rfl | rfl
      · exact e.left.symm
      · exact e.right.symm
    · rfl
  unfold edgeVector
  split
  · congr 2 <;> simp [min_eq_left e.ordered.le, max_eq_right e.ordered.le]
  · rename_i hn
    apply False.elim ∘ hn
    rw [min_eq_left e.ordered.le, max_eq_right e.ordered.le, he]
    exact ⟨e.ordered, e.edge, e.weight⟩

/-- The integer matrix, extended by linearity on finitely supported functions. -/
def first (G : Graph V) (N r : ℕ) :
    (Source V N r →₀ ℤ) →ₗ[ℤ] (Target G N r →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun a ↦ row N (edgeVector G N r) a.val

theorem first_single (G : Graph V) (a : Source V N r) :
    first G N r (Finsupp.single a 1) = row N (edgeVector G N r) a.val := by
  rw [first, Finsupp.linearCombination_single, one_smul]

/-- Classes of the genuine basis vectors, extended by zero and made
symmetric. No conditions on the graph beyond its upper triangle. -/
def cls (G : Graph V) (N r : ℕ) (i j : V) (a : V → ℕ) :=
  (first G N r).range.mkQ (edgeVector G N r i j a)

theorem cls_relations (G : Graph V) (N r : ℕ) : Relations N r (cls G N r) where
  flip i j a := congrArg (first G N r).range.mkQ (edgeVector_flip G N r i j a)
  erase i j a s t := congrArg (first G N r).range.mkQ (edgeVector_erase G N r i j a s t)
  eqn a hp hw := by
    have h : (first G N r).range.mkQ (row N (edgeVector G N r) a) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨_, first_single G (N := N) (r := r) ⟨a, hp, hw⟩⟩
    simpa only [row, map_sum, apply_ite (⇑(first G N r).range.mkQ), map_zero, cls] using h

theorem cls_zero_iff (e : Target G N r) :
    cls G N r e.i e.j e.b = 0 ↔ Finsupp.single e (1 : ℤ) ∈ (first G N r).range := by
  rw [cls, edgeVector_target, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem largeSupport_mem (e : Target G N r) (h : 4 ≤ #{k | 0 < e.b k} + r) :
    Finsupp.single e (1 : ℤ) ∈ (first G N r).range :=
  (cls_zero_iff e).mp ((cls_relations G N r).largeSupport e.ordered.ne e.left e.right e.weight h)

theorem surj_of_classes (h : ∀ e : Target G N r, cls G N r e.i e.j e.b = 0) :
    Function.Surjective (first G N r) := by
  intro f
  change f ∈ (first G N r).range
  refine Finsupp.induction_linear f (Submodule.zero_mem _) (fun _ _ ↦ Submodule.add_mem _) ?_
  intro e z
  have h1 := (cls_zero_iff e).mp (h e)
  have hz := (first G N r).range.smul_mem z h1
  simpa [Finsupp.smul_single] using hz

/-- The integral matrix is onto whenever the internal degree exceeds
`(m-1)(v-2)+2`. This holds even for disconnected graphs. -/
theorem high_surjective (G : Graph V) (N r : ℕ) (hr : 2 ≤ r) :
    Function.Surjective (first G N r) := by
  apply surj_of_classes
  exact fun e ↦ (cls_relations G N r).high hr e.ordered.ne e.left e.right e.weight

end ChromaticSlice

end
end CommutingLifts
