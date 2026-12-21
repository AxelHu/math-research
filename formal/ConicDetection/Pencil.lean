import ConicDetection.NoRepeats

/-!
# Rigidity from a bound on a row statistic along lines

The error threshold depends on the number of possible zeros on a
line through the given witness. No choice of character is necessary.
-/

namespace ConicDetection.Near

open Finset PhaseDetection.Refinement

variable {I J V K E : Type*} [Fintype I] [Fintype J] {r d : ℕ}

/-- Capacity of one column, retaining the equality case. -/
theorem capacity [DecidableEq I] (c : I → ℕ) (small : ∀ i, c i ≤ r) :
    (∑ i, c i) ≤ Fintype.card I * (r - 1) + #{i | r ≤ c i} := by
  let s : Finset I := {i | r ≤ c i}
  calc
    _ ≤ ∑ i, ((r - 1) + if i ∈ s then 1 else 0) := by
      apply sum_le_sum
      intro i _
      have hi := small i
      split_ifs with h
      · omega
      · have hl : ¬r ≤ c i := fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)
        omega
    _ = _ := by simp [sum_add_distrib, s]

theorem count_fibers [DecidableEq I] (g : J → I) :
    (∑ i, #{t | g t = i}) = Fintype.card J := by
  simpa using sum_fiberwise univ g (fun _ => (1 : ℕ))

/-- In each column of the incidence matrix there are more than d full cells. -/
theorem many [DecidableEq I] (g : J → I)
    (small : ∀ i, #{t | g t = i} ≤ r)
    (ht : Fintype.card I * (r - 1) + d < Fintype.card J) :
    d < #{i | r ≤ #{t | g t = i}} := by
  apply Nat.lt_of_add_lt_add_left
  exact ht.trans_le (by rw [← count_fibers g]; exact capacity _ small)

variable [Field K] [DecidableEq K] [AddCommGroup V] [Module K V] [AddCommMonoid E]
variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I}
variable {X Y U W : I → V} {f : V → E}

/-- A single column suffices. One may count all sites at which both
solutions agree in a cell, even if the designated permutation differs. -/
theorem pencil_cells (j : I) (sites : I → Finset J)
    (sub : ∀ i, sites i ⊆ hits L (X i) (Y j))
    (sub' : ∀ i, sites i ⊆ hits L (U i) (W j))
    (hL : Agreement L r) (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : d < #{i | r ≤ #(sites i)})
    (hsep : r < Fintype.card J) (hm : Match L π τ X Y)
    (hd : (∑ i, f (X i)) ≠ ∑ i, f (Y i)) (hw : Match L π τ U W)
    (hbound : ∀ s : Finset K, (∀ t ∈ s,
      (∑ i, f (U i + t • X i)) = ∑ i, f (W i + t • Y i)) → #s ≤ d) :
    ∃ (t : K) (v : V), (∀ i, U i + t • X i = v) ∧ ∀ i, W i + t • Y i = v := by
  classical
  let full := univ.filter (fun i => r ≤ #(sites i))
  have along (t : K) : Match L π τ (U + t • X) (W + t • Y) :=
    (matchingSpace L π τ).add_mem (show (U,W) ∈ matchingSpace L π τ from hw)
      ((matchingSpace L π τ).smul_mem t (show (X,Y) ∈ matchingSpace L π τ from hm))
  have vanish (i : I) (hi : i ∈ full) :
      ∃ t : K, U i + t • X i = W j + t • Y j := by
    have hz (a : J) (ha : a ∈ sites i) : L a (U i - W j) = 0 := by
      rw [map_sub,mem_hits.mp (sub' i ha),sub_self]
    obtain ⟨b,hb⟩ := hL.common_line hsep (sites i) (mem_filter.mp hi).2
      (sub_ne_zero.mpr (disjoint hL hn hm hd i j))
      (fun a ha => by rw [map_sub, mem_hits.mp (sub i ha), sub_self]) _ hz
    refine ⟨-b, ?_⟩
    rw [smul_sub] at hb
    rw [neg_smul, neg_smul]
    have hu : U i = (b • X i - b • Y j) + W j := sub_eq_iff_eq_add.mp hb
    rw [hu]
    abel
  choose! root he using vanish
  by_contra hno
  have inj : Set.InjOn root full := by
    intro a ha b hb hab
    by_contra hab'
    have heq : (U + root a • X) a = (U + root a • X) b := by
      change U a + root a • X a = U b + root a • X b
      rw [he a ha, hab, he b hb]
    obtain ⟨v,hv,hw'⟩ := repeated hL hn hsep hm hd (along (root a)) hab' heq
    exact hno ⟨root a,v,hv,hw'⟩
  apply ht.not_ge
  rw [← card_image_of_injOn inj]
  apply hbound
  intro t ht'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht'
  by_contra h
  exact disjoint hL hn (along (root i)) (f := f) h i j (he i hi)

/-- All solutions are scalar multiples of a witness, up to translation.
A bound on finite sets suffices even when K is infinite. -/
theorem pencil (hL : Agreement L r) (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : Fintype.card I * (r - 1) + d < Fintype.card J)
    (hsep : r < Fintype.card J) (hm : Match L π τ X Y)
    (hd : (∑ i, f (X i)) ≠ ∑ i, f (Y i)) (hw : Match L π τ U W)
    (hbound : ∀ s : Finset K, (∀ t ∈ s,
      (∑ i, f (U i + t • X i)) = ∑ i, f (W i + t • Y i)) → #s ≤ d) :
    ∃ (t : K) (v : V), (∀ i, U i + t • X i = v) ∧ ∀ i, W i + t • Y i = v := by
  classical
  have hi : Nonempty I := by
    by_contra h
    letI : IsEmpty I := not_nonempty_iff.mp h
    exact hd (by simp)
  obtain ⟨j⟩ := hi
  let g := fun t => π t j
  let sites := fun i => univ.filter (fun t => g t = i)
  have sub (i : I) : sites i ⊆ hits L (X i) (Y j) := by
    intro t h
    have eq : π t j = i := (mem_filter.mp h).2
    exact mem_hits.mpr (by rw [← eq, (hm t j).1])
  have sub' (i : I) : sites i ⊆ hits L (U i) (W j) := by
    intro t h
    have eq : π t j = i := (mem_filter.mp h).2
    exact mem_hits.mpr (by rw [← eq, (hw t j).1])
  apply pencil_cells j sites sub sub' hL hn _ hsep hm hd hw hbound
  exact many g (fun i => (card_le_card (sub i)).trans
    (hL _ _ (disjoint hL hn hm hd i j))) ht

end ConicDetection.Near
