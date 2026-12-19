import MovingExceptions.RationalCovers
import MovingExceptions.SmallFactors

/-! Product covers with unrelated cardinalities. A common rational
similarity-dimension upper bound d/q suffices. -/
noncomputable section
namespace MovingExceptions.Fixed
open Module Set MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

variable {I : Type*} [Fintype I] {K : I → Set ℝ} {m : I → ℕ} {d q : ℕ}

theorem product_dimension (hq : 0 < q) (h : ∀ i, LineCover (m i) d q (K i)) :
    dimH (Set.pi Set.univ K) ≤ ((↑(d * Fintype.card I) : ℝ≥0) / q : ℝ≥0) := by
  classical
  let C := ∏ i, (m i)^d
  let A (N : ℕ) := ∀ i, Addresses (m i) N d
  letI : ∀ N, Fintype (A N) := fun N => inferInstanceAs
    (Fintype (∀ i, Addresses (m i) N d))
  apply cover_dimension _ (C := C) hq A
  · intro N hn
    unfold A
    rw [Fintype.card_pi (α := fun i => Addresses (m i) N d)]
    refine le_trans (Finset.prod_le_prod' fun i _ => addresses_le (m i) N d hn) ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,pow_mul]
  intro N hn
  choose U hu hd using fun i => (h i).blocks N hn
  refine ⟨fun a => Set.pi Set.univ (fun i => U i (a i)),?_,?_⟩
  · intro x hx
    choose a ha using fun i => mem_iUnion.mp (hu i (hx i (mem_univ _)))
    exact mem_iUnion.mpr ⟨a,fun i _ => ha i⟩
  intro a
  apply ediam_le_of_forall_dist_le
  intro x hx y hy
  exact (dist_pi_le_iff (by positivity)).mpr fun i =>
    hd i (a i) (x i) (hx i (mem_univ _)) (y i) (hy i (mem_univ _))

theorem three_lines {m' : Fin 3 → ℕ} {K' : Fin 3 → Set ℝ}
    (h : ∀ i : Fin 3, LineCover (m' i) 5 8 (K' i)) :
    dimH (Set.pi Set.univ K') < 2 := by
  have ht := product_dimension (by decide) h
  apply ht.trans_lt
  rw [Fintype.card_fin,ENNReal.coe_div (by norm_num),ENNReal.coe_natCast]
  norm_num
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

end MovingExceptions.Fixed
