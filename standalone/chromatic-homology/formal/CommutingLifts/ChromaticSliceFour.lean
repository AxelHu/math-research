module
public import CommutingLifts.ChromaticSliceSharp

/-!
# The four-point interior relations in the higher degree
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

/-- A labelled four-set. -/
structure Distinct4 {V : Type*} (i j k l : V) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

omit [Fintype V] [LinearOrder V] in
theorem Distinct4.first (h : Distinct4 i j k l) : Distinct4 j i k l :=
  ⟨h.ij.symm,h.jk,h.jl,h.ik,h.il,h.kl⟩

omit [Fintype V] [LinearOrder V] in
theorem Distinct4.mid (h : Distinct4 i j k l) : Distinct4 i k j l :=
  ⟨h.ik,h.ij,h.il,h.jk.symm,h.kl,h.jl⟩

omit [Fintype V] [LinearOrder V] in
theorem Distinct4.last (h : Distinct4 i j k l) : Distinct4 i j l k :=
  ⟨h.ij,h.il,h.ik,h.jl,h.jk,h.kl.symm⟩

omit [Fintype V] in
theorem Distinct4.card (h : Distinct4 i j k l) : #({i,j,k,l} : Finset V) = 4 :=
  card_eq_four.mpr ⟨i,j,k,l,h.ij,h.ik,h.il,h.jk,h.jl,h.kl,rfl⟩

omit [Fintype V] in
theorem Distinct4.of_card (h : #({i,j,k,l} : Finset V) = 4) : Distinct4 i j k l := by
  have hi : i ∉ ({j,k,l} : Finset V) := by
    intro hi
    rw [insert_eq_of_mem hi] at h
    have h1 : #({j,k,l} : Finset V) ≤ #({k,l} : Finset V) + 1 := card_insert_le _ _
    have h2 : #({k,l} : Finset V) ≤ #({l} : Finset V) + 1 := card_insert_le _ _
    simp only [card_singleton] at h2
    omega
  rw [card_insert_of_notMem hi] at h
  have hj : j ∉ ({k,l} : Finset V) := by
    intro hj
    rw [insert_eq_of_mem hj] at h
    have h2 : #({k,l} : Finset V) ≤ #({l} : Finset V) + 1 := card_insert_le _ _
    simp only [card_singleton] at h2
    omega
  rw [card_insert_of_notMem hj] at h
  have hk : k ≠ l := by intro e; simp [e] at h
  simp at hi hj
  exact ⟨hi.1, hi.2.1, hi.2.2, hj.1, hj.2, hk⟩

/-- Edge `ij`, exterior deficit `x` at `k` and `y` at `l`. -/
def four (u : V → V → (V → ℕ) → P) (i j k l : V) (x y : ℕ) :=
  u i j (dot l y + dot k x)

theorem Relations.four_flip (hu : Relations N r u) (i j k l : V) (x y : ℕ) :
    four u i j k l x y = four u j i k l x y := hu.flip _ _ _

theorem Relations.tie (hu : Relations N 1 u) (h : Distinct4 i j k l) (hw : x+x+1 ≤ N) :
    four u i j k l x x = 0 := by
  apply hu.dispersed h.ij (by simp [dot_ne h.il, dot_ne h.ik])
    (by simp [dot_ne h.jl, dot_ne h.jk]) (by simpa [sum_add_distrib] using hw)
  intro a
  simp only [Pi.add_apply, sum_add_distrib, dot_total]
  by_cases ha : a = k
  · subst a; rw [dot_same, dot_ne h.kl]; omega
  rw [dot_ne ha]
  unfold dot
  split <;> omega

theorem Relations.reflect4 (hu : Relations N 1 u) (h : Distinct4 i j k l)
    (hxy : y < x) (hw : x+y+1 ≤ N) :
    four u i j k l x y + four u i k j l (N-x) y = 0 := by
  apply hu.swap h.ij h.ik h.jk (dot_ne h.il _) (dot_ne h.jl _) (dot_ne h.kl _)
    (s := N-y) (by omega) (by omega) (by omega) (by omega)
  · intro a
    unfold dot
    split <;> omega
  · rw [dot_total]; omega

theorem Relations.step4 (hu : Relations N 1 u) (h : Distinct4 i j k l)
    (hy : 0 < y) (hx : y < x) (hz : y ≤ z) (hw : x+z+1 = N) :
    four u i j k l x y + (four u i k j l z y + four u i l j k z x) = 0 := by
  let b := dot l y + dot k x
  have hi : b i = 0 := by simp [b, dot_ne h.il, dot_ne h.ik]
  have hj : b j = 0 := by simp [b, dot_ne h.jl, dot_ne h.jk]
  have hk : b k = x := by simp [b, dot_ne h.kl]
  have hl : b l = y := by simp [b, dot_ne h.kl.symm]
  have hb (a) (hak : a ≠ k) (hal : a ≠ l) : b a = 0 :=
    by simp [b, dot_ne hak, dot_ne hal]
  have hz' (a) : z+b a ≤ N := by
    by_cases hak : a = k
    · subst a; omega
    by_cases hal : a = l
    · subst a; omega
    rw [hb a hak hal]; omega
  have h0 := hu.test h.ij hi hj (s := N+1-y) (by omega) hz' (by omega)
    (by simp only [b, Pi.add_apply, sum_add_distrib, dot_total]; omega)
  have er (a : V) (f : V → ℕ) (t : ℕ) : u i a (f + dot a t) = u i a f := by
    have hd : dot i 0 = 0 := by ext; simp [dot]
    simpa only [hd, add_zero] using hu.erase i a f 0 t
  have h1 : u i k (b + dot j z) = four u i k j l z y := by
    unfold b four; rw [add_right_comm, er]
  have h2 : u i l (b + dot j z) = four u i l j k z x := by
    unfold b four; rw [add_comm (dot l y), add_right_comm, er]
  rw [sum_inside ({k,l} : Finset V), sum_pair h.kl, hk, hl, h1, h2,
    ite_eq_left (show N < N+1-y+x by omega),
    ite_eq_left (show N < N+1-y+y by omega)] at h0
  · exact h0
  · intro a ha
    simp at ha
    rw [hb a ha.1 ha.2, ite_eq_right (by omega)]

end ChromaticSlice

end
end CommutingLifts
