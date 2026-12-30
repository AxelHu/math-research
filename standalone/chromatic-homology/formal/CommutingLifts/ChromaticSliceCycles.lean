module
public import CommutingLifts.ChromaticSliceDeficits

/-!
# Universal triangle labels at m = 4 and the simplicial cycle equations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {G : Graph V} {w : V → V → V → P} {i j k : V}

/-- Triangle cycles: symmetric in three vertices, supported on cliques,
killed by two, with zero sum at every edge. No division is used. -/
structure Cycle (G : Graph V) (w : V → V → V → P) : Prop where
  flip (i j k : V) : w i j k = w j i k
  mid (i j k : V) : w i j k = w i k j
  diag (i k : V) : w i i k = 0
  absent (i j k : V) : ¬ G (min i j) (max i j) → w i j k = 0
  double (i j k : V) : w i j k + w i j k = 0
  boundary (i j : V) : (∑ k, w i j k) = 0

theorem Cycle.end_left (h : Cycle G w) (i j : V) : w i j i = 0 :=
  (h.mid i j i).trans (h.diag i j)

theorem Cycle.end_right (h : Cycle G w) (i j : V) : w i j j = 0 :=
  (h.flip i j j).trans (h.end_left j i)

def tri (G : Graph V) (i j k : V) : Coker G 2 1 :=
  cls G 2 1 i j (dot k 1)

theorem tri_diag (G : Graph V) (i k : V) : tri G i i k = 0 := cls_diag G 2 1 i _

theorem tri_flip (G : Graph V) (i j k : V) : tri G i j k = tri G j i k :=
  (cls_relations G 2 1).flip _ _ _

theorem tri_end (G : Graph V) (i j : V) : tri G i j i = 0 := by
  have h := (cls_relations G 2 1).edge_erase i j 0 1
  simpa [tri, cls_empty] using h

theorem tri_end' (G : Graph V) (i j : V) : tri G i j j = 0 :=
  (tri_flip G i j j).trans (tri_end G j i)

theorem tri_mid (G : Graph V) (i j k : V) : tri G i j k = tri G i k j := by
  by_cases hij : i=j
  · subst j; rw [tri_diag,tri_end]
  by_cases hik : i=k
  · subst k; rw [tri_end,tri_diag]
  by_cases hjk : j=k
  · rw [hjk]
  exact (cls_relations G 2 1).mid3 hij hik hjk (x := 1) (by decide) (by decide)

theorem tri_double (G : Graph V) (i j k : V) : tri G i j k + tri G i j k = 0 := by
  by_cases hij : i=j
  · subst j; simp [tri_diag]
  by_cases hik : i=k
  · subst k; simp [tri_end]
  by_cases hjk : j=k
  · subst k; simp [tri_end']
  have he : tri G i j k + tri G i k j = 0 :=
    (cls_relations G 2 1).reflect3 hij hik hjk (x := 1) (by decide) (by decide)
  rw [tri_mid G i k j] at he
  exact he

theorem tri_boundary (G : Graph V) (i j : V) : (∑ k, tri G i j k) = 0 := by
  by_cases h : i=j
  · subst j; simp [tri_diag]
  have he := (cls_relations G 2 1).boundary i (dot j 1) (dot_ne h 1) (by simp)
  refine Eq.trans ?_ he
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = i
  · subst k; simp [tri_end]
  rw [ite_eq_left hk]
  exact tri_mid G i j k

theorem tri_cycle (G : Graph V) : Cycle G (tri G) where
  flip := tri_flip G
  mid := tri_mid G
  diag := tri_diag G
  absent _ _ k h := read_absent (first G 2 1).range.mkQ h (dot k 1)
  double := tri_double G
  boundary := tri_boundary G

theorem Cycle.post {A : Type*} [AddCommGroup A] (h : Cycle G w) (f : P →ₗ[ℤ] A) :
    Cycle G (fun i j k ↦ f (w i j k)) where
  flip i j k := congrArg f (h.flip i j k)
  mid i j k := congrArg f (h.mid i j k)
  diag i k := by rw [h.diag, map_zero]
  absent i j k ha := by rw [h.absent i j k ha, map_zero]
  double i j k := by rw [← map_add, h.double, map_zero]
  boundary i j := by rw [← map_sum, h.boundary, map_zero]

theorem tri_ext (f : Coker G 2 1 →ₗ[ℤ] P) (he : ∀ i j k, f (tri G i j k) = 0) :
    f = 0 := by
  apply coker_ext_zero
  intro e
  have hw := e.weight
  rcases Nat.eq_zero_or_pos (∑ k, e.b k) with h | h
  · rw [total_zero h, cls_empty, map_zero]
  obtain ⟨k,hk⟩ := total_one (a := e.b) (by omega)
  rw [hk]
  exact he e.i e.j k

theorem coker_double (x : Coker G 2 1) : x+x=0 := by
  have he : (LinearMap.id + LinearMap.id : Coker G 2 1 →ₗ[ℤ] Coker G 2 1) = 0 := by
    apply tri_ext
    exact tri_double G
  exact LinearMap.congr_fun he x

end ChromaticSlice

end
end CommutingLifts
