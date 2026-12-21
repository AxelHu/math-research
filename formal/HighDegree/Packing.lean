import HighDegree.Gaps
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# From pair counts to the number of invisible summands

The estimate with a free cutoff L suffices to bound the number of
misses by O(d^(2/3)). We allow any subset of natural indices at most d.
-/

namespace HighDegree.Gaps

open Finset

def pairsAt (S : Finset ℕ) (k : ℕ) := S.filter fun i => i+k ∈ S

theorem packing (S : Finset ℕ) (d L : ℕ) (small : ∀ i ∈ S, i ≤ d)
    (few : ∀ k, 0 < k → k ≤ L → #(pairsAt S k) ≤ 2*k) :
    #S ≤ L*(2*L) + (d+L+1)/(L+1) := by
  let B := (range L).biUnion fun i => pairsAt S (i+1)
  let G := S \ B
  have short : #B ≤ L*(2*L) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ range L, 2*L := sum_le_sum fun i hi =>
        (few _ (Nat.succ_pos i) (mem_range.mp hi)).trans
          (Nat.mul_le_mul_left 2 (mem_range.mp hi))
      _ = _ := by simp
  have separated (i j : ℕ) (hi : i ∈ G) (hj : j ∈ G) (hlt : i < j) : i+L < j := by
    by_contra h
    have hs := (mem_sdiff.mp hi).1
    have ht := (mem_sdiff.mp hj).1
    apply (mem_sdiff.mp hi).2
    apply mem_biUnion.mpr
    refine ⟨j-i-1, mem_range.mpr (by omega), mem_filter.mpr ⟨hs, ?_⟩⟩
    rwa [show i+(j-i-1+1)=j by omega]
  have long : #G ≤ (d+L+1)/(L+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos L)).mpr
    have hh : #(G ×ˢ range (L+1)) ≤ #(range (d+L+1)) := by
      apply card_le_card_of_injOn (fun x => x.1+x.2)
      · rintro ⟨i,u⟩ h
        obtain ⟨hi,hu⟩ := mem_product.mp h
        have h1 := small i (mem_sdiff.mp hi).1
        have h2 := mem_range.mp hu
        exact mem_range.mpr (by dsimp; omega)
      · rintro ⟨i,u⟩ h ⟨j,v⟩ h' eq
        obtain ⟨hi,hu⟩ := mem_product.mp h
        obtain ⟨hj,hv⟩ := mem_product.mp h'
        have h1 := mem_range.mp hu
        have h2 := mem_range.mp hv
        change i+u = j+v at eq
        have hs := separated i j hi hj
        have ht := separated j i hj hi
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    simpa using hh
  have sub : B ⊆ S := by
    intro j hj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hi).1
  have eq : #G + #B = #S := card_sdiff_add_card_eq_card sub
  omega

/-- Apply the polynomial root estimate to the doubled starting indices.
The hypotheses state the range, recurrence, and two elementary field
nonvanishing conditions explicitly. -/
theorem exceptional_bound {K : Type*} [Field K] (d : K) (n L : ℕ)
    (u : ℕ → K)
    (step : ∀ i < n, u (i+1) * b d (2*i) = u i * a d (2*i))
    (safe : ∀ i < L, b d (-1+2*i) ≠ 0)
    (inj : ∀ i ≤ n, ∀ j ≤ n, (2*i : K) = 2*j → i = j)
    (S : Finset ℕ) (hits : ∀ i ∈ S, i ≤ n ∧ u i = 1) :
    #S ≤ L*(2*L) + (n+L+1)/(L+1) := by
  classical
  apply packing S n L (fun i hi => (hits i hi).1)
  intro k hk hL
  let f := fun i : ℕ => (2*i : K)
  have hinj : Set.InjOn f (pairsAt S k : Set ℕ) := by
    intro i hi j hj eq
    exact inj i (hits i (mem_filter.mp hi).1).1 j (hits j (mem_filter.mp hj).1).1 eq
  rw [← card_image_of_injOn hinj]
  apply pair_bound d k hk (fun i hi => safe i (hi.trans_le hL))
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,ht⟩ := mem_filter.mp hi
  have hu := hits (i+k) ht
  refine ⟨fun j => u (i+j), (hits i hs).2, hu.2, ?_⟩
  intro j hj
  have hstep := step (i+j) (by omega)
  simpa only [f, Nat.cast_add, mul_add, Nat.add_assoc] using hstep

end HighDegree.Gaps
