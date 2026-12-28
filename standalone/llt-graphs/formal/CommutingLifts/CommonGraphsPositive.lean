module
public import CommutingLifts.CommonGraphsEnd
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Universal simultaneous graph families for second row of size at most two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Cuts
variable {n : ℕ}

theorem split_pairs {z : Fin n} {s : Finset (Fin n)} (hs : ∀ i ∈ s, i < z)
    {M : Type*} [AddCommMonoid M] (f : Fin n × Fin n → M) :
    ∑ p ∈ edgePairs (insert z s), f p = (∑ p ∈ edgePairs s, f p) +
       ∑ i ∈ s, f (i,z) := by
  have hz : z ∉ s := fun h => (hs _ h).false
  have he : edgePairs (insert z s) = edgePairs s ∪ s ×ˢ {z} := by
    ext ⟨i,j⟩
    simp only [in_pairs,mem_insert,mem_union,mem_product,mem_singleton]
    constructor
    · rintro ⟨rfl|h,rfl|k,l⟩
      · exact l.false.elim
      · exact (lt_asymm l (hs _ k)).elim
      · exact Or.inr ⟨h,rfl⟩
      exact Or.inl ⟨h,k,l⟩
    rintro (⟨h,k,l⟩|⟨h,rfl⟩)
    · exact ⟨Or.inr h,Or.inr k,l⟩
    exact ⟨Or.inr h,Or.inl rfl,hs _ h⟩
  have hd : Disjoint (edgePairs s) (s ×ˢ {z}) := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ h k
    have hj : j = z := mem_singleton.mp (mem_product.mp k).2
    subst j
    exact hz (in_pairs.mp h).2.1
  rw [he,sum_union hd,sum_product]
  simp

namespace Endpoints

variable (E : Endpoints n) (A : Attacks n)

abbrev Index := (↥(edgePairs E.through)) ⊕ (↥E.before)

def family : E.Index → Multi n
  | .inl p => graph A {p.val.1,p.val.2}
  | .inr i => clipped A i.val E.b E.z

theorem expansion (ha : Interval A) (c : Labels n) :
    profile A 2 c = ∑ i : E.Index, X ^ (E.family A i).score c := by
  rw [profile,ite_eq_right (by decide : (2:ℕ) ≠ 0),at_two,at_one]
  simp only [singleton,Fintype.sum_sum_type,family]
  let f : Fin n × Fin n → ℤ[X] := fun p => X ^ (graph A {p.1,p.2}).score c
  let g : Fin n → ℤ[X] := fun i => X ^ (clipped A i E.b E.z).score c
  have hs :
      (∑ i ∈ E.before, f (i,E.z)) + (∑ i ∈ E.before, f (i,E.b)) =
      (∑ i ∈ E.before, (X : ℤ[X]) ^ out A c i) + ∑ i ∈ E.before, g i := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i h => E.move A c ha ((E.small _ h).trans E.ab)
  have hc :
      f (E.a,E.z) + f (E.a,E.b) + f (E.b,E.z) =
        X ^ out A c E.a + X ^ out A c E.b + X ^ out A c E.z := E.corner A c ha
  change (∑ p ∈ edgePairs univ, f p) - (∑ i, (X:ℤ[X]) ^ out A c i) =
    (∑ p : ↥(edgePairs E.through), f p.val) + ∑ i : ↥E.before, g i.val
  rw [← sum_subtype (edgePairs E.through) (fun _ => Iff.rfl) f,
    ← sum_subtype E.before (fun _ => Iff.rfl) g,E.all,
    split_pairs E.almost_lt,split_pairs E.through_lt,
    sum_insert E.second,sum_insert E.first,sum_insert E.first,
    sum_insert E.last,sum_insert E.second,sum_insert E.first]
  have h := congrArg₂ (· + ·) hs hc
  rw [sub_eq_iff_eq_add]
  calc
    _ = (∑ p ∈ edgePairs E.through, f p) +
         (((∑ i ∈ E.before, f (i,E.z)) + (∑ i ∈ E.before, f (i,E.b))) +
           (f (E.a,E.z) + f (E.a,E.b) + f (E.b,E.z))) := by ring
    _ = _ := by rw [h]; ring

end Endpoints

theorem zero (A : Attacks n) : Counting (profile A 0) := by
  refine ⟨Unit,inferInstance,fun _ => graph A ∅,fun c => ?_⟩
  simp [profile,at_zero,score]

theorem first (A : Attacks (n+1)) : Counting (profile A 1) := by
  let z := Fin.last n
  let s := (univ : Finset (Fin (n+1))).erase z
  refine ⟨↥s,inferInstance,fun i => graph A {i.val},fun c => ?_⟩
  have hz : out A c z = 0 := sum_eq_zero fun j _ => fee_zero A c (Fin.le_last j)
  rw [profile,ite_eq_right (by decide : (1:ℕ) ≠ 0),at_one,at_zero]
  simp only [singleton]
  rw [← sum_erase_add _ _ (mem_univ z),hz,pow_zero,add_sub_cancel_right]
  exact sum_subtype s (fun _ => Iff.rfl) (fun i => (X : ℤ[X]) ^ out A c i)

theorem second (A : Attacks n) (hn : 4 ≤ n) (ha : Interval A) :
    Counting (profile A 2) := by
  let E := Endpoints.lastThree (n := n) (by omega)
  exact ⟨E.Index,inferInstance,E.family A,E.expansion A ha⟩

end Cuts

end CommonGraphs

end
end CommutingLifts
