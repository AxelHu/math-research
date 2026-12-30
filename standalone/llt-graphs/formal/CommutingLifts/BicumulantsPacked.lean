module
public import CommutingLifts.BicumulantsNewton

/-!
# Simultaneous interpolation for disjoint Ferrers boards
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

/-- Each tag labels one diagram after closing gaps. Empty tags are allowed. -/
structure Packed (B G : Type*) where
  tag : B → G
  pos : B → Bi
  unique : ∀ {i j}, tag i = tag j → pos i = pos j → i = j
  lower : ∀ j a, a ≤ pos j → ∃ i, tag i = tag j ∧ pos i = a

namespace Packed

open Matrix
variable {B G R : Type*} [CommRing R] [Fintype B] (D : Packed B G)
  (x y : G → ℕ → R)

def slot (g : G) (a : Bi) (j : B) : R :=
  if g = D.tag j then x g (D.pos j).1 ^ a.1 * y g (D.pos j).2 ^ a.2 else 0

def raw (u : B → G) (e : B → Bi) : Matrix B B R :=
  .of fun i j => D.slot x y (u i) (e i) j

def triangle : Matrix B B R :=
  .of fun i j => if D.tag i = D.tag j then
    Newton.basis (x (D.tag j)) (D.pos i).1 (D.pos j).1 *
    Newton.basis (y (D.tag j)) (D.pos i).2 (D.pos j).2 else 0

def series (u : B → G) (e : B → Bi) : Matrix B B R :=
  .of fun i j => if u i = D.tag j then
    Newton.coeff (x (u i)) (e i).1 (D.pos j).1 *
    Newton.coeff (y (u i)) (e i).2 (D.pos j).2 else 0

omit [Fintype B] in
theorem triangle_support {i j : B} (h : D.triangle x y i j ≠ 0) :
    D.tag i = D.tag j ∧ D.pos i ≤ D.pos j := by
  rw [triangle,of_apply] at h
  split at h
  · rename_i ht
    refine ⟨ht,?_,?_⟩
    · by_contra! h'
      rw [Newton.vanishes _ h',zero_mul] at h
      contradiction
    · by_contra! h'
      rw [Newton.vanishes _ h',mul_zero] at h
      contradiction
  · contradiction

omit [Fintype B] in
theorem series_support {u : B → G} {e : B → Bi} {i j : B} (h : D.series x y u e i j ≠ 0) :
    u i = D.tag j ∧ D.pos j ≤ e i := by
  rw [series,of_apply] at h
  split at h
  · rename_i ht
    refine ⟨ht,?_,?_⟩
    · by_contra! h'
      rw [Newton.above _ h',zero_mul] at h
      contradiction
    · by_contra! h'
      rw [Newton.above _ h',mul_zero] at h
      contradiction
  · contradiction

def past (j : B) := univ.filter fun i => D.tag i = D.tag j ∧ D.pos i ≤ D.pos j

theorem expand_past (j : B) (f : Bi → R) :
    (∑ k ∈ D.past j, f (D.pos k)) =
      ∑ i ∈ range ((D.pos j).1+1), ∑ l ∈ range ((D.pos j).2+1), f (i,l) := by
  rw [← sum_product']
  apply sum_bij (fun k _ => D.pos k)
  · intro k hk
    obtain ⟨_,ht,hx,hy⟩ := mem_filter.mp hk
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  · intro i hi k hk he
    exact D.unique ((mem_filter.mp hi).2.1.trans (mem_filter.mp hk).2.1.symm) he
  · intro a ha
    simp only [mem_product,mem_range,Nat.lt_succ_iff] at ha
    obtain ⟨i,hi,he⟩ := D.lower j a ha
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi,he.symm ▸ (show a ≤ D.pos j from ha)⟩,he⟩
  · intros
    rfl

theorem factorization (u : B → G) (e : B → Bi) :
    D.raw x y u e = D.series x y u e * D.triangle x y := by
  ext i j
  rw [Matrix.mul_apply,← sum_subset (subset_univ (D.past j)) (by
    intro k _ hk
    apply mul_eq_zero_of_right
    by_contra hn
    exact hk (mem_filter.mpr ⟨mem_univ _,D.triangle_support x y hn⟩))]
  rw [raw,of_apply,slot]
  split
  · rename_i he
    let f (p : Bi) :=
      (Newton.coeff (x (u i)) (e i).1 p.1 * Newton.basis (x (u i)) p.1 (D.pos j).1) *
      (Newton.coeff (y (u i)) (e i).2 p.2 * Newton.basis (y (u i)) p.2 (D.pos j).2)
    have he' : (∑ k ∈ D.past j, f (D.pos k)) =
        x (u i) (D.pos j).1 ^ (e i).1 * y (u i) (D.pos j).2 ^ (e i).2 := by
      rw [D.expand_past]
      simp only [f, ← Finset.mul_sum,← Finset.sum_mul, Newton.expansion]
    rw [← he']
    apply sum_congr rfl
    intro k hk
    have ht := (mem_filter.mp hk).2.1
    rw [series,of_apply,ite_eq_left (he.trans ht.symm),triangle,of_apply,ite_eq_left ht,← he]
    dsimp only [f]
    ring
  · rename_i he
    symm
    apply sum_eq_zero
    intro k hk
    by_cases h : D.series x y u e i k = 0
    · rw [h,zero_mul]
    · exact False.elim (he ((D.series_support x y h).1.trans (mem_filter.mp hk).2.1))

end Packed

end Bicumulants

end
end CommutingLifts
