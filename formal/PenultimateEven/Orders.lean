import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Rigidity of the orders of the three-line brackets in Section 4.
The sums below are integers, even when the underlying geometry is in
positive characteristic. -/

open Finset

namespace PenultimateEven

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

structure Cycles (g : ι → Finset ι) : Prop where
  size : 5 ≤ Fintype.card ι
  degree : ∀ i, (g i).card = 2
  loopless : ∀ i, i ∉ g i
  symm : ∀ {i j}, i ∈ g j → j ∈ g i

def selected (g : ι → Finset ι) (i j : ι) : ℤ :=
  if j ∈ g i then 0 else 1

def weight (g : ι → Finset ι) (i j k : ι) : ℤ :=
  (selected g i j + selected g i k) * (1 + selected g j k)

/-- Multiply the order equation by the number of labelings. Each
comparison can have its own positive multiplier. -/
def OrderEquation (g : ι → Finset ι) (c : ι → ι → ℤ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∃ d : ℤ, 0 < d ∧ c j k + d * weight g i j k = c i k + d * weight g j i k

variable {g : ι → Finset ι} {c : ι → ι → ℤ} {i j k : ι}

theorem OrderEquation.neighbors (H : OrderEquation g c) (G : Cycles g)
    (hi : i ≠ k) (hj : j ≠ k) (hne : c i k ≠ c j k) : j ∈ g i := by
  by_contra hn
  have hni : i ∉ g j := fun h => hn (G.symm h)
  have hij : i ≠ j := fun h => hne (congrArg (fun t => c t k) h)
  obtain ⟨d,_,he⟩ := H _ _ _ hij hi hj
  have hw : weight g i j k = weight g j i k := by
    unfold weight
    rw [show selected g i j = 1 by simp [selected,hn],
        show selected g j i = 1 by simp [selected,hni]]
    ring
  rw [hw] at he
  exact hne (add_right_cancel he).symm

theorem OrderEquation.constant (H : OrderEquation g c) (G : Cycles g)
    (hi : i ≠ k) (hj : j ≠ k) : c i k = c j k := by
  by_contra hne
  let U := (univ : Finset ι).erase k
  let A := U.filter fun v => c v k = c i k
  let B := U \ A
  have hU : 4 ≤ U.card := by
    dsimp [U]
    rw [card_erase_of_mem (mem_univ k),card_univ]
    have := G.size
    omega
  have subA : A ⊆ U := filter_subset _ _
  have eq : A.card + B.card = U.card := by
    dsimp [B]
    rw [card_sdiff_of_subset subA]
    have := card_le_card subA
    omega
  have left (z : ι) (hz : z ∈ U) (hz' : c z k ≠ c i k) : A ⊆ g z := by
    intro x hx
    have p := mem_filter.mp hx
    exact H.neighbors G (mem_erase.mp hz).1 (mem_erase.mp p.1).1
      (fun e => hz' (e.trans p.2))
  have right (z : ι) (hz : z ∈ U) (hz' : c z k = c i k) : B ⊆ g z := by
    intro x hx
    have p := mem_sdiff.mp hx
    exact H.neighbors G (mem_erase.mp hz).1 (mem_erase.mp p.1).1
      (fun e => p.2 (mem_filter.mpr ⟨p.1,e.symm.trans hz'⟩))
  have hA := card_le_card (left j (mem_erase.mpr ⟨hj,mem_univ _⟩) (fun e => hne e.symm))
  have hB := card_le_card (right i (mem_erase.mpr ⟨hi,mem_univ _⟩) rfl)
  rw [G.degree] at hA hB
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (g k).card by rw [G.degree]; decide)
  have hzU : z ∈ U := mem_erase.mpr ⟨ne_of_mem_of_not_mem hz (G.loopless k),mem_univ _⟩
  have bk : k ∉ U := fun h => (mem_erase.mp h).1 rfl
  by_cases p : c z k = c i k
  · have sub : insert k B ⊆ g z := insert_subset (G.symm hz) (right z hzU p)
    have bound := card_le_card sub
    have hkB : k ∉ B := fun h => bk (mem_sdiff.mp h).1
    rw [card_insert_of_notMem hkB, G.degree] at bound
    omega
  have sub : insert k A ⊆ g z := insert_subset (G.symm hz) (left z hzU p)
  have bound := card_le_card sub
  rw [card_insert_of_notMem (fun h => bk (subA h)), G.degree] at bound
  omega

theorem OrderEquation.triangle (H : OrderEquation g c) (G : Cycles g)
    (hj : j ∈ g i) (hk : k ∈ g i) (hne : j ≠ k) : k ∈ g j := by
  by_contra h
  have hij := (ne_of_mem_of_not_mem hj (G.loopless i)).symm
  have hik := (ne_of_mem_of_not_mem hk (G.loopless i)).symm
  have hi := G.symm hj
  obtain ⟨d,hd,he⟩ := H i j k hij hik hne
  rw [H.constant G hik hne] at he
  simp [weight,selected,hj,hk,hi,h] at he
  omega

omit [Fintype ι] in
/-- Index each fiber by the labelings having the three marked lines
at positions 0,j,k. Two center swaps give a bijection between the
fibers at 0,j,k and 0,i,k through the same intermediate labeling. -/
theorem sum_orders
    (F : ι → ι → Type*) [∀ j k, Fintype (F j k)]
    (v : ∀ j k, F j k → ℤ)
    (nonempty : ∀ j k, j ≠ k → Nonempty (F j k))
    (step : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∃ f : F j k ≃ F i k, ∀ x,
        v j k x + weight g i j k = v i k (f x) + weight g j i k) :
    OrderEquation g (fun j k => ∑ x, v j k x) := by
  intro i j k hij hik hjk
  obtain ⟨f, hf⟩ := step i j k hij hik hjk
  have ne := nonempty j k hjk
  have pos : 0 < Fintype.card (F j k) := Fintype.card_pos_iff.mpr ne
  refine ⟨Fintype.card (F j k), by omega, ?_⟩
  have hs : (∑ x, (v j k x + weight g i j k)) =
      ∑ x : F j k, (v i k (f x) + weight g j i k) :=
    sum_congr rfl (fun x _ => hf x)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, Equiv.sum_comp f (v i k)] at hs
  exact hs

end PenultimateEven
