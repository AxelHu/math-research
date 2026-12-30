module
public import CommutingLifts.ChromaticSliceTriangle

/-!
# The remaining three-vertex equations and their boundary stars
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}
variable {i j k l : V} {x y z : ℕ}

theorem Relations.noFour (hu : Relations N 1 u) (hm : NoMiddle u N)
    (h : Distinct4 i j k l) (hx : 0 < x) (hy : 0 < y) (hw : x+y+1 ≤ N) :
    four u i j k l x y = 0 := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · unfold four
    rw [add_comm]
    exact hu.zero4 hm h.last hxy hx (by omega)
  · subst x; exact hu.tie h hw
  · exact hu.zero4 hm h hxy hy hw

theorem Relations.reflect3 (hu : Relations N 1 u) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : 0 < x) (hw : x < N) :
    u i j (dot k x) + u i k (dot j (N-x)) = 0 := by
  have he := hu.swap hij hik hjk (b := 0) rfl rfl rfl (s := N) (t := N-x) (x := x)
    le_rfl (by omega) (by omega) (by omega) (fun _ ↦ by simp) (by simp; omega)
  simpa only [zero_add] using he

theorem Relations.mid3 (hu : Relations N 1 u) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : 0 < x) (hw : x < N) :
    u i j (dot k x) = u i k (dot j x) := by
  have h1 := hu.reflect3 hjk hij.symm hik.symm (x := N-x) (by omega) (by omega)
  have h2 := hu.reflect3 hjk.symm hik.symm hij.symm (x := N-x) (by omega) (by omega)
  rw [Nat.sub_sub_self hw.le, hu.flip j i, hu.flip j k] at h1
  rw [Nat.sub_sub_self hw.le, hu.flip k i] at h2
  exact add_left_cancel (h1.trans h2.symm)

theorem Relations.edge_erase (hu : Relations N r u) (i j : V) (a : V → ℕ) (s : ℕ) :
    u i j (a + dot i s) = u i j a := by
  have he : dot j 0 = 0 := by ext; simp [dot]
  simpa only [he, add_zero] using hu.erase i j a s 0

/-- A boundary star has all its spokes active, even at zero leaves. -/
theorem Relations.boundary (hu : Relations N r u) (i : V) (b : V → ℕ) (hi : b i = 0)
    (hw : (∑ l, b l) + r = N) :
    (∑ j, if j ≠ i then u i j b else 0) = 0 := by
  let a := b + dot i (N+1)
  have hai : a i = N+1 := by simp [a, hi]
  have he {j} (hj : j ≠ i) : a j = b j := by simp [a, dot_ne hj]
  have h0 := hu.star a i (by
    intro j
    by_cases hj : j = i
    · subst j; omega
    rw [he hj]
    have := entry_le_total b j
    omega) (by simp only [a, Pi.add_apply, sum_add_distrib, dot_total]; omega)
    (fun j l h hj hl ↦ by rw [he hj, he hl]; have := pair_le_total b h; omega)
  refine Eq.trans ?_ h0
  refine sum_congr rfl fun j _ ↦ ?_
  have h' : N < a i + a j := by omega
  simp [h', show u i j a = u i j b from hu.edge_erase _ _ _ _]

theorem Relations.step3 (hu : Relations N 1 u) (hm : NoMiddle u N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : 0 < x) (hz : 0 < z) (hw : x+z+1=N) :
    u i j (dot k x) + u i k (dot j z) = 0 := by
  let b := dot j z + dot k x
  have he := hu.boundary i b (by simp [b, dot_ne hij, dot_ne hik])
    (by simp only [b, Pi.add_apply, sum_add_distrib, dot_total]; omega)
  have hzero (l : V) (hl : l ∉ ({j,k} : Finset V)) :
      (if l ≠ i then u i l b else 0) = 0 := by
    split
    · rename_i hli
      simp at hl
      exact hu.noFour hm (i := i) (j := l) (k := k) (l := j)
        ⟨hli.symm,hik,hij,hl.2,hl.1,hjk.symm⟩ hx hz hw.le
    · rfl
  have h1 : u i j b = u i j (dot k x) := by
    unfold b; rw [hu.flip i j, hu.flip i j, add_comm, hu.edge_erase]
  have h2 : u i k b = u i k (dot j z) := by
    unfold b; rw [hu.flip i k, hu.flip i k, hu.edge_erase]
  rw [sum_inside _ _ hzero, sum_pair hjk, ite_eq_left hij.symm, ite_eq_left hik.symm,
    h1, h2] at he
  exact he

theorem Relations.triangle3 (hu : Relations N 1 u) (hn : 3 ≤ N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    u i j (dot k 2) + u i j (dot k (N-1)) + u i j (dot k (N-1)) = 0 := by
  let a := dot k 2 + dot i (N-1) + dot j (N-1)
  have hi : a i = N-1 := by simp [a, dot_ne hik, dot_ne hij]
  have hj : a j = N-1 := by simp [a, dot_ne hjk, dot_ne hij.symm]
  have hk : a k = 2 := by simp [a, dot_ne hik.symm, dot_ne hjk.symm]
  have hrest (t) (ht : t ∉ ({i,j,k} : Finset V)) : a t = 0 := by
    simp at ht
    simp [a, dot_ne ht.1, dot_ne ht.2.1, dot_ne ht.2.2]
  have hmax (t) : a t ≤ N := by
    by_cases ht : t ∈ ({i,j,k} : Finset V)
    · simp at ht; rcases ht with rfl | rfl | rfl <;> omega
    rw [hrest t ht]; exact Nat.zero_le _
  have h0 := hu.triangle a hij hik hjk (fun t ↦ by have := hmax t; omega)
    (by simp only [a, Pi.add_apply, sum_add_distrib, dot_total]; omega)
    (by omega) (by omega) (by omega)
    (fun t ht m _ ↦ by rw [hrest t ht, zero_add]; exact hmax m)
  have h1 : u i j a = u i j (dot k 2) := hu.erase _ _ _ _ _
  have h2 : u i k a = u i k (dot j (N-1)) := by
    unfold a; rw [add_comm, ← add_assoc, add_right_comm, hu.erase]
  have h3 : u j k a = u j k (dot i (N-1)) := by
    unfold a; rw [add_comm (dot k 2), add_right_comm, hu.erase]
  rw [h1,h2,h3,hu.mid3 hik hij hjk.symm (by omega) (by omega),
    hu.mid3 hjk hij.symm hik.symm (by omega) (by omega), hu.flip j i] at h0
  exact h0

theorem Relations.zero3 (hu : Relations N 1 u) (hm : NoMiddle u N) (hn : 3 ≤ N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hx : 0<x) (hw : x<N) :
    u i j (dot k x) = 0 := by
  have eq (a : ℕ) (ha : 1 ≤ a) (hb : a<N) : u i j (dot k a) = u i j (dot k 1) := by
    induction a, ha using Nat.le_induction with
    | base => rfl
    | succ a hat ih =>
      have h1 := hu.step3 hm hij hik hjk (x := a) (z := N-(a+1)) hat (by omega) (by omega)
      have h2 := hu.reflect3 hij hik hjk (x := a+1) (by omega) hb
      exact (add_right_cancel (h2.trans h1.symm)).trans (ih (by omega))
  have h2 := hu.reflect3 hij hik hjk (x := 1) (by omega) (by omega)
  rw [hu.mid3 hik hij hjk.symm (by omega) (by omega), eq (N-1) (by omega) (by omega)] at h2
  have h3 := hu.triangle3 hn hij hik hjk
  rw [eq 2 (by omega) (by omega), eq (N-1) (by omega) (by omega), h2, zero_add] at h3
  exact (eq x hx hw).trans h3

/-- All exterior states are determined by the middle four-vertex states.
No graph condition or restriction on the coefficient group is needed. -/
theorem Relations.zero_of_noMiddle (hu : Relations N 1 u) (hm : NoMiddle u N) (hn : 3 ≤ N)
    (hij : i ≠ j) {b : V → ℕ} (hi : b i = 0) (hj : b j = 0)
    (hw : (∑ l, b l) + 1 ≤ N) : u i j b = 0 := by
  let s : Finset V := {a | 0 < b a}
  have hs (t) : t ∈ s ↔ 0 < b t := by simp [s]
  by_cases h : 3 ≤ #s
  · exact hu.largeSupport hij hi hj hw (show 4 ≤ #s + 1 by omega)
  by_cases h2 : #s = 2
  · obtain ⟨k,l,hkl,hpair⟩ := card_eq_two.mp h2
    have hk : 0 < b k := (hs k).mp (by simp [hpair])
    have hl : 0 < b l := (hs l).mp (by simp [hpair])
    have hd : Distinct4 i j k l := by
      refine ⟨hij,?_,?_,?_,?_,hkl⟩ <;> intro h <;> subst_vars <;> omega
    have he : b = dot l (b l) + dot k (b k) := by
      ext t
      by_cases htk : t = k
      · subst t; simp [dot_ne hkl]
      by_cases htl : t = l
      · subst t; simp [dot_ne hkl.symm]
      have hz := (hs t).not.mp (by simp [hpair, htk, htl])
      simp [dot_ne htk, dot_ne htl, Nat.eq_zero_of_not_pos hz]
    rw [he]
    exact hu.noFour hm hd hk hl (Nat.add_le_add_right (pair_le_total b hkl) 1 |>.trans hw)
  by_cases h1 : #s = 1
  · obtain ⟨k,hk⟩ := card_eq_one.mp h1
    have hpos : 0 < b k := (hs k).mp (by simp [hk])
    have hik : i ≠ k := by intro he; subst k; omega
    have hjk : j ≠ k := by intro he; subst k; omega
    have he : b = dot k (b k) := by
      ext t
      by_cases htk : t = k
      · subst t; simp
      have hz := (hs t).not.mp (by simp [hk, htk])
      rw [dot_ne htk, Nat.eq_zero_of_not_pos hz]
    rw [he]
    have := entry_le_total b k
    exact hu.zero3 hm hn hij hik hjk hpos (by omega)
  have h0 : s = ∅ := card_eq_zero.mp (by omega)
  apply hu.dispersed hij hi hj hw
  intro t
  have := (hs t).not.mp (by simp [h0])
  omega

theorem test_zero_of_noMiddle {G : Graph V} {f : Test G N 1 P} (hf : Descends f)
    (hm : NoMiddle (readPair f) N) (hn : 3 ≤ N) : f = 0 :=
  test_zero fun e ↦ ((descends_iff f).mp hf).zero_of_noMiddle hm hn
    e.ordered.ne e.left e.right e.weight

/-- For odd truncations `m≥5` the higher group is always zero. -/
theorem odd_surjective (G : Graph V) (hN : 3 ≤ N) (hn : N%2=1) :
    Function.Surjective (first G N 1) := by
  have hm : NoMiddle (cls G N 1) N := fun _ _ _ _ _ _ _ h ↦ by omega
  exact surj_of_classes fun e ↦ (cls_relations G N 1).zero_of_noMiddle hm hN
    e.ordered.ne e.left e.right e.weight

end ChromaticSlice

end
end CommutingLifts
