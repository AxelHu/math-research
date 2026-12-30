module
public import CommutingLifts.MatroidTestsBag

/-!
# Tutte tests with a variable set of inversion copies
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Polynomial Restrictions Bag

namespace OnPairs

variable {s d : ℕ} (A : OnPairs s d) {I J : Type*} [Fintype I] [Fintype J]

/-- Tutte specialization with copies indexed by any finite set. -/
def poly (tag : I → Edge s) : ℤ[X] :=
  ∑ U : Finset I with A.good tag U, (X-1)^(U.card-d)

theorem poly_eq (x : I → Edge s) (y : J → Edge s) (e : I ≃ J)
    (he : ∀ i, y (e i) = x i) : A.poly x = A.poly y := by
  rw [poly, poly, sum_filter, sum_filter]
  refine Fintype.sum_equiv e.finsetCongr _ _ fun U => ?_
  have hg : A.good y (e.finsetCongr U) ↔ A.good x U := by
    rw [good, good, Equiv.finsetCongr_apply, coe_map, Set.image_image]
    simp only [Equiv.coe_toEmbedding, he]
  rw [hg, Equiv.finsetCongr_apply, card_map]

theorem poly_hist (x : I → Edge s) (y : J → Edge s) (he : hist x = hist y) :
    A.poly x = A.poly y := by
  trans A.poly (Sigma.fst : Numbered (hist x) → _)
  · exact A.poly_eq x _ (relabel x) (label x)
  rw [he]
  exact (A.poly_eq y _ (relabel y) (label y)).symm

theorem poly_tutte (x y : I → Clr s) :
    A.tutte x y = A.poly (fun i => s(x i,y i)) := by
  rw [tutte,poly]
  refine sum_congr (filter_congr ?_) fun _ _ => rfl
  intro U _
  have h : support x y U = ((fun i => s(x i,y i)) '' (U : Set I)) ∩ A.M.E := by
    rw [A.ground]
    ext e
    constructor
    · rintro ⟨i, hi, hne, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hne, trivial⟩
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      exact ⟨i, hi, h.1, rfl⟩
  rw [h, A.M.closure_inter_ground, good]

variable (tag : I → Edge s)

/-- Keep just those copies in the specified mask. The rank of the test
matroid stays fixed even if the mask fails to span. -/
def masked (m : Finset I) : ℤ[X] :=
  ∑ U : Finset I, if U ⊆ m ∧ A.good tag U then (X-1)^(U.card-d) else 0

theorem masked_eq (m : Finset I) :
    A.masked tag m = A.poly (tag ∘ (Subtype.val : ↥m → I)) := by
  let e : ↥m ↪ I := Function.Embedding.subtype _
  rw [masked, ← sum_filter, poly]
  symm
  apply sum_bij (fun J _ => J.map e)
  · intro J hJ
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro i hi
      obtain ⟨u,_,rfl⟩ := mem_map.mp hi
      exact u.prop
    · rw [good, coe_map, Set.image_image]
      exact (mem_filter.mp hJ).2
  · exact fun _ _ _ _ he => map_injective e he
  · intro J hJ
    have hm := (mem_filter.mp hJ).2.1
    let b : ↥J ↪ ↥m := ⟨fun i => ⟨i.val,hm i.prop⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : ↥m => a.val) h)⟩
    let U := J.attach.map b
    have he : U.map e = J := by
      ext i
      constructor
      · intro hi
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
        obtain ⟨v,_,rfl⟩ := mem_map.mp hu
        exact v.prop
      · exact fun hi => mem_map.mpr ⟨⟨i,hm hi⟩,mem_map.mpr ⟨⟨i,hi⟩,mem_attach _ _,rfl⟩,rfl⟩
    refine ⟨U, mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
    have hg := (mem_filter.mp hJ).2.2
    rw [← he,good,coe_map,Set.image_image] at hg
    exact hg
  · exact fun U _ => by rw [card_map]

end OnPairs

end MatroidTests

end
end CommutingLifts
