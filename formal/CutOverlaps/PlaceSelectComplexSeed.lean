import CutOverlaps.PlaceSelectComplexSchedule
import CutOverlaps.PlaceSelectBase

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

open scoped Pointwise

variable {G : Finset Mat}

theorem Bright.contains (b : Bright G) : G.Nonempty := by
  by_contra empty
  obtain ⟨A,h,_,_,P,p,a,c,k,_,d,_⟩ := b
  have t : A = 1 := by
    clear d
    induction h using Submonoid.closure_induction with
    | mem Y y => exact (empty ⟨Y,y⟩).elim
    | one => rfl
    | mul _ _ _ _ x y => rw [x,y,one_mul]
  rw [t,mul_one,adj p] at d
  have z : a = 1 := by simpa [diag2] using (congrArg (fun W : Mat => W 0 0) d).symm
  have f : c = 1 := by simpa [diag2] using (congrArg (fun W : Mat => W 1 1) d).symm
  rw [z,f] at k
  exact k.false

theorem Bright.schedule (ok : ∀ Y ∈ G, Signed Y) (b : Bright G) :
    ∃ D : Finset Mat, G ⊆ D ∧ Frame D ∧ Schedule G D := by
  obtain ⟨E,sub,allow,d⟩ := b.dense.frame ok
  obtain ⟨n,r⟩ := b.rich ok
  obtain ⟨Y,hy⟩ := b.contains
  let D := insert 1 (E ∪ Layer G n)
  have extend : E ⊆ D := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  refine ⟨D,sub.trans extend,d.mono extend,?_,?_,?_⟩
  · intro W hw
    rcases Finset.mem_insert.mp hw with rfl|w
    · exact one_mem _
    rcases Finset.mem_union.mp w with a|a
    · exact allow W a
    exact (read_layer a).word
  · exact ⟨0,1,Finset.mem_insert_self _ _,Y,extend (sub hy),by simp [Layer],
      by simpa [Layer] using hy⟩
  refine ⟨n,?_⟩
  intro X x f g hf hg
  obtain ⟨h,hh,u,v,w⟩ := r X x f g hf hg
  exact ⟨h,⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hh),hh⟩,u,v,w⟩

end Twist

end CutOverlaps.PlaceSelect
