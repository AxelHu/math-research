import MovingExceptions.ProductBlocks

/-! Product covers with one unrestricted real coordinate. This avoids
any general product formula for Hausdorff dimension. -/
noncomputable section
namespace MovingExceptions.Fixed
open Module Set MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

theorem interval_cover (q : ℕ) (a : ℝ) : LineCover 2 q q (Set.Icc a (a+1)) := by
  refine ⟨by decide,?_,(2:ℝ)⁻¹,fun i x => (x+a+i.val)/2,by norm_num,by simp [inv_pow],?_,?_⟩
  · intro x hx y hy
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · intro i x y
    rw [Real.dist_eq,Real.dist_eq,
      show (x+a+i.val)/2 - (y+a+i.val)/2 = (x-y)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_of_eq (by ring)
  intro x hx
  apply mem_iUnion.mpr
  by_cases h : x ≤ a+1/2
  · refine ⟨0,2*x-a,⟨by linarith [hx.1],by linarith⟩,?_⟩
    simp
  · refine ⟨1,2*x-a-1,⟨by linarith,by linarith [hx.2]⟩,?_⟩
    simp
    ring

variable {I : Type*} [Fintype I] {K : I → Set ℝ} {m : I → ℕ} {d q : ℕ}

theorem product_free (hq : 0 < q) (h : ∀ i, LineCover (m i) d q (K i)) :
    dimH (Set.pi Set.univ K ×ˢ (Set.univ : Set ℝ)) ≤
      ((↑(d * Fintype.card I + q) : ℝ≥0) / q : ℝ≥0) := by
  classical
  have hs : Set.pi Set.univ K ×ˢ (Set.univ : Set ℝ) ⊆
      ⋃ a : ℤ, Set.pi Set.univ K ×ˢ Set.Icc (a:ℝ) (a+1) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⌊x.2⌋,hx.1,Int.floor_le x.2,(Int.lt_floor_add_one x.2).le⟩
  apply (dimH_mono hs).trans
  rw [dimH_iUnion]
  refine iSup_le fun a => ?_
  let C := ∏ i, (m i)^d
  let A (N : ℕ) := (∀ i, Addresses (m i) N d) × Addresses 2 N q
  letI : ∀ N, Fintype (A N) := fun N => inferInstanceAs
    (Fintype ((∀ i, Addresses (m i) N d) × Addresses 2 N q))
  apply cover_dimension _ (C := C*2^q) hq A
  · intro N hn
    unfold A
    rw [Fintype.card_prod,Fintype.card_pi (α := fun i => Addresses (m i) N d)]
    refine (Nat.mul_le_mul (Finset.prod_le_prod' fun i _ => addresses_le (m i) N d hn)
      (addresses_le 2 N q hn)).trans ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,pow_add,pow_mul]
    unfold C
    exact le_of_eq (by ring)
  intro N hn
  choose U hu hd using fun i => (h i).blocks N hn
  obtain ⟨V,hv,he⟩ := (interval_cover q a).blocks N hn
  refine ⟨fun j => Set.pi Set.univ (fun i => U i (j.1 i)) ×ˢ V j.2,?_,?_⟩
  · intro x hx
    choose t ht using fun i => mem_iUnion.mp (hu i (hx.1 i (mem_univ _)))
    obtain ⟨b,hb⟩ := mem_iUnion.mp (hv hx.2)
    exact mem_iUnion.mpr ⟨(t,b),fun i _ => ht i,hb⟩
  intro j
  apply ediam_le_of_forall_dist_le
  intro x hx y hy
  rw [Prod.dist_eq]
  exact max_le ((dist_pi_le_iff (by positivity)).mpr fun i =>
    hd i (j.1 i) (x.1 i) (hx.1 i (mem_univ _)) (y.1 i) (hy.1 i (mem_univ _)))
    (he j.2 x.2 hx.2 y.2 hy.2)

theorem eight_free {m' : Fin 8 → ℕ} {K' : Fin 8 → Set ℝ}
    (h : ∀ i, LineCover (m' i) 6 25 (K' i)) :
    dimH (Set.pi Set.univ K' ×ˢ (Set.univ : Set ℝ)) < 3 := by
  apply (product_free (by decide) h).trans_lt
  rw [Fintype.card_fin,ENNReal.coe_div (by norm_num),ENNReal.coe_natCast]
  norm_num
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

end MovingExceptions.Fixed
