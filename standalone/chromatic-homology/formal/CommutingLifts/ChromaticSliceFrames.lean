module
public import CommutingLifts.ChromaticSliceThree

/-!
# Unordered four-sets from three adjacent transpositions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {A : Type*}

private theorem cancel_vertex {a : V} {s t : Finset V} (ha : a ∉ s) (hb : a ∉ t)
    (h : insert a s = insert a t) : s = t := by
  simpa [ha, hb] using congrArg (fun u : Finset V ↦ u.erase a) h

/-- The coordinates used below do not depend on an ordering of a four-set. -/
theorem frame_eq (f : V → V → V → V → A)
    (hf : ∀ {i j k l}, Distinct4 i j k l → f i j k l = f j i k l)
    (hm : ∀ {i j k l}, Distinct4 i j k l → f i j k l = f i k j l)
    (hl : ∀ {i j k l}, Distinct4 i j k l → f i j k l = f i j l k)
    {a b c d : V} (h0 : Distinct4 a b c d) {i j k l : V} (h : Distinct4 i j k l)
    (he : ({i,j,k,l} : Finset V) = {a,b,c,d}) : f i j k l = f a b c d := by
  have lastTwo {x y : V} (hd : Distinct4 a b x y)
      (hxy : ({x,y} : Finset V) = {c,d}) : f a b x y = f a b c d := by
    have hc : c ∈ ({x,y} : Finset V) := by rw [hxy]; simp
    simp at hc
    rcases hc with rfl | rfl
    · have hy := cancel_vertex (by simp [hd.kl]) (by simp [h0.kl]) hxy
      have : y = d := singleton_inj.mp hy
      rw [this]
    · rw [pair_comm] at hxy
      have hx := cancel_vertex (by simp [hd.kl.symm]) (by simp [h0.kl]) hxy
      have : x = d := singleton_inj.mp hx
      rw [hl hd, this]
  have lastThree {x y z : V} (hd : Distinct4 a x y z)
      (hxyz : ({x,y,z} : Finset V) = {b,c,d}) : f a x y z = f a b c d := by
    have hb : b ∈ ({x,y,z} : Finset V) := by rw [hxyz]; simp
    simp at hb
    rcases hb with rfl | rfl | rfl
    · exact lastTwo hd (cancel_vertex (by simp [hd.jk, hd.jl]) (by simp [h0.jk,h0.jl]) hxyz)
    · rw [insert_comm] at hxyz
      rw [hm hd]
      exact lastTwo hd.mid
        (cancel_vertex (by simp [hd.jk.symm, hd.kl]) (by simp [h0.jk,h0.jl]) hxyz)
    · rw [pair_comm y, insert_comm] at hxyz
      rw [hl hd, hm hd.last]
      exact lastTwo hd.last.mid
        (cancel_vertex (by simp [hd.jl.symm, hd.kl.symm]) (by simp [h0.jk,h0.jl]) hxyz)
  have ha : a ∈ ({i,j,k,l} : Finset V) := by rw [he]; simp
  simp at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact lastThree h (cancel_vertex (by simp [h.ij,h.ik,h.il]) (by simp [h0.ij,h0.ik,h0.il]) he)
  · rw [insert_comm] at he
    rw [hf h]
    exact lastThree h.first
      (cancel_vertex (by simp [h.ij.symm,h.jk,h.jl]) (by simp [h0.ij,h0.ik,h0.il]) he)
  · rw [insert_comm j, insert_comm] at he
    rw [hm h, hf h.mid]
    exact lastThree h.mid.first
      (cancel_vertex (by simp [h.ik.symm,h.jk.symm,h.kl]) (by simp [h0.ij,h0.ik,h0.il]) he)
  · rw [pair_comm k, insert_comm j, insert_comm] at he
    rw [hl h, hm h.last, hf h.last.mid]
    exact lastThree h.last.mid.first
      (cancel_vertex (by simp [h.il.symm,h.jl.symm,h.kl.symm]) (by simp [h0.ij,h0.ik,h0.il]) he)

end ChromaticSlice

end
end CommutingLifts
