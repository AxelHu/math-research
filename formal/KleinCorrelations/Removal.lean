import KleinCorrelations.Triple

/-!
# Removing all third commutators from a subdirect product

At every coordinate the three other sites supply pair kernels which
generate in pairs. Two of the three quotients are cyclic. For each
noncyclic quotient we require a section and a common quotient map
capturing all such pairs simultaneously. The graph-theoretic
verification of these hypotheses is separate.
-/

namespace KleinCorrelations

open scoped commutatorElement
open Subgroup

variable {I : Type*} {F : I → Type*} [∀ i, Group (F i)]
variable {D : Type*} [Group D]

class Subdirect (H : Subgroup (∀ i, F i)) : Prop where
  onto : ∀ i, H.map (Pi.evalMonoidHom F i) = ⊤

variable {H : Subgroup (∀ i, F i)} [Subdirect H] {p : (∀ i, F i) →* D}

instance pairKernel.normal (i j : I) : (pairKernel H i j).Normal :=
  pairKernel_normal H i j (Subdirect.onto i)

/-- The input data supplied by the component partitions. No derived
subgroup membership or commutator inclusion is assumed. -/
structure PairConditions (H : Subgroup (∀ i, F i)) [Subdirect H] (i j k l : I) : Prop where
  jk : pairKernel H i j ⊔ pairKernel H i k = ⊤
  jl : pairKernel H i j ⊔ pairKernel H i l = ⊤
  kl : pairKernel H i k ⊔ pairKernel H i l = ⊤
  cyclicK : IsCyclic (F i ⧸ pairKernel H i k)
  cyclicL : IsCyclic (F i ⧸ pairKernel H i l)
  endpoint : IsCyclic (F i ⧸ pairKernel H i j) ∨
    (∃ P, pairKernel H i j ⊔ P = ⊤ ∧ pairKernel H i j ⊓ P = ⊥)

/-- A distinguished partner and a common quotient recording all partners. -/
structure Site (H : Subgroup (∀ i, F i)) [Subdirect H] (p : (∀ i, F i) →* D) (i : I) where
  j : I
  k : I
  l : I
  cover : ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l
  pairs : PairConditions H i j k l
  kernel : ∀ x ∈ H, p x = 1 → x i ∈ pairKernel H i j

variable [DecidableEq I]

lemma Site.remove {i : I} (s : Site H p i) {x : ∀ i, F i} (hx : x ∈ H) (hp : p x = 1)
    (ht : x i ∈ third (⊤ : Subgroup (F i))) : Pi.mulSingle i (x i) ∈ ⁅H,H⁆ := by
  letI := s.pairs.cyclicK
  letI := s.pairs.cyclicL
  have hn : x i ∈ ⁅⁅pairKernel H i s.j, (⊤ : Subgroup (F i))⁆, (⊤ : Subgroup (F i))⁆ := by
    rcases s.pairs.endpoint with hc | ⟨P, hP, hP'⟩
    · rw [← cyclic_kernel s.pairs.jk, cyclic_both s.pairs.jk]
      exact ht
    · rw [← split_third hP hP']
      exact ⟨s.kernel x hx hp, ht⟩
  have hm := mem_map_of_mem (MonoidHom.mulSingle F i) (triple_kernels s.pairs.jk s.pairs.jl s.pairs.kl hn)
  rw [Subgroup.map_sup] at hm
  have cover' : ∀ t, t = i ∨ t = s.j ∨ t = s.l ∨ t = s.k := by
    intro t
    exact (s.cover t).imp_right (fun h => h.imp_right Or.symm)
  exact sup_le (isolated_triple H i _ _ _ s.cover) (isolated_triple H i _ _ _ cover') hm

variable [Finite I]

omit [DecidableEq I] in
lemma third_product :
    third (⊤ : Subgroup (∀ i, F i)) =
      Subgroup.pi Set.univ (fun i => third (⊤ : Subgroup (F i))) := by
  unfold third
  rw [← pi_top (f := F) Set.univ, commutator_pi_pi_of_finite, commutator_pi_pi_of_finite]

/-- Remove the common quotient image first, then the individual
coordinates. This is the third-commutator reduction in the paper. -/
theorem remove_third (onto : H.map p = ⊤) (sites : ∀ i, Site H p i) :
    H ⊓ Subgroup.pi Set.univ (fun i => third (⊤ : Subgroup (F i))) ≤ ⁅H,H⁆ := by
  rw [← third_product]
  rintro x ⟨hx, hx'⟩
  have he : p x ∈ (third H).map p := by
    have hm := mem_map_of_mem p hx'
    unfold third at hm ⊢
    rw [map_commutator, map_commutator, onto]
    rw [map_commutator, map_commutator] at hm
    exact commutator_mono (commutator_mono le_top le_top) le_top hm
  obtain ⟨y, hy, hey⟩ := mem_map.mp he
  have hz : y⁻¹ * x ∈ H := H.mul_mem (H.inv_mem (third_le H hy)) hx
  have hp : p (y⁻¹ * x) = 1 := by rw [map_mul, map_inv, hey, inv_mul_cancel]
  have hy' : y ∈ third (⊤ : Subgroup (∀ i, F i)) :=
    commutator_mono (commutator_mono le_top le_top) le_top hy
  have ht := (third (⊤ : Subgroup (∀ i, F i))).mul_mem
    ((third (⊤ : Subgroup (∀ i, F i))).inv_mem hy') hx'
  rw [third_product, mem_pi] at ht
  have hd : y⁻¹ * x ∈ ⁅H,H⁆ := pi_mem_of_mulSingle_mem _
    (fun i => (sites i).remove hz hp (ht i trivial))
  have hd' : y ∈ ⁅H,H⁆ := commutator_mono (commutator_le_self H) le_rfl hy
  simpa only [mul_inv_cancel_left] using ⁅H,H⁆.mul_mem hd' hd

end KleinCorrelations
